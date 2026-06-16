// Copyright 2022-2023 Quarkslab
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <exception>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// clang-format off: Compatibility.h must come before ida headers
#include "quokka/Compatibility.h"
// clang-format on
#include <pro.h>
#include <bytes.hpp>
#include <entry.hpp>
#include <funcs.hpp>
#include <gdl.hpp>
#include <graph.hpp>
#include <ida.hpp>
#include <loader.hpp>
#include <nalt.hpp>
#include <typeinf.hpp>
#include <xref.hpp>
#ifdef HAS_HEXRAYS
#include <hexrays.hpp>
#endif

#include "absl/container/flat_hash_set.h"
#include "absl/strings/str_format.h"

#include "quokka/Block.h"
#include "quokka/Function.h"
#include "quokka/Imports.h"
#include "quokka/Logger.h"
#include "quokka/ProtoWrapper.h"
#include "quokka/Segment.h"
#include "quokka/Settings.h"
#include "quokka/Util.h"

namespace quokka {

static constexpr Quokka::EdgeType GetEdgeType(size_t out_degree) {
  switch (out_degree) {
    case 0:  // No outgoing edges (end of function)
      return Quokka::EdgeType::Quokka_EdgeType_EDGE_UNKNOWN;
    case 1:  // 1 outgoing edge: unconditional jump
      return Quokka::EdgeType::Quokka_EdgeType_EDGE_JUMP_UNCOND;
    case 2:  // 2 edges -> condition
      return Quokka::EdgeType::Quokka_EdgeType_EDGE_JUMP_COND;
    default:  // 2+ edges -> switch
      return Quokka::EdgeType::Quokka_EdgeType_EDGE_JUMP_INDIR;
  }
}

// Index of the flow-chart block whose range contains `ea`, or -1 if none.
static int NodeContaining(const qflow_chart_t& chart, ea_t ea) {
  for (int i = 0; i < chart.node_qty(); ++i) {
    const qbasic_block_t& block = chart.blocks[i];
    if (ea >= block.start_ea && ea < block.end_ea)
      return i;
  }
  return -1;
}

// True iff the instruction at `insn_ea` leaves only by falling through to
// `next_ea` (fl_F) with no jump/call flow. IDA's qflow_chart starts a block at
// any referenced/labeled head (incl. data/offset refs into code); Ghidra's
// SimpleBlockModel splits only at flow targets, so such a boundary is an
// IDA-only artifact. Calls keep their boundary, preserving FC_CALL_ENDS.
static bool EndsWithFallthroughOnly(ea_t insn_ea, ea_t next_ea) {
  xrefblk_t xref;
  bool falls_through = false;
  for (bool ok = xref.first_from(insn_ea, XREF_ALL); ok; ok = xref.next_from()) {
    if (!xref.iscode)
      continue;
    switch (xref.type) {
      case fl_F:
        if (xref.to == next_ea)
          falls_through = true;
        break;
      case fl_JN:
      case fl_JF:
      case fl_CN:
      case fl_CF:
        return false;
      default:
        break;
    }
  }
  return falls_through;
}

Function::Function(func_t* func_p) {
  assert(func_p != nullptr);

  this->InitFromAddr(func_p->start_ea);
  this->ExportBody(func_p);
}

Function::Function(ea_t start_, std::string name_) : func_type(TYPE_IMPORTED) {
  this->InitFromAddr(start_);
  this->name = std::move(name_);
}

void Function::InitFromAddr(ea_t addr) {
  this->start_addr = addr;

  try {
    this->segment = &GetSegment(this->start_addr);
  } catch (const std::out_of_range& e) {
    std::throw_with_nested(std::runtime_error(absl::StrFormat(
        "Function at address 0x%x doesn't belong to any segment",
        this->start_addr)));
  }

  this->file_offset = get_fileregion_offset(this->start_addr);

  // Get function name (not mangled)
  this->name = GetName(this->start_addr, false);

  // Get the mangled function name, store it only if different
  std::string mangled_name = GetName(this->start_addr, true);
  if (mangled_name != this->name)
    this->mangled_name = std::move(mangled_name);

  this->ExportPrototype(addr);
}

void Function::ExportPrototype(ea_t addr) {
  tinfo_t tif;
  qstring decl;

  // QLOGI << absl::StrFormat("Exporting prototype for function at address 0x%08x",
  //                          this->start_addr);

  func_t* func = get_func(addr);

  if (func != nullptr) {
    if (!get_tinfo(&tif, addr)) {
      QLOGW << absl::StrFormat(
          "Cannot get type information for function at address 0x%08x: %s",
          this->start_addr, name.c_str());
      return;
    }

    // qstring name;
    // tif.get_type_name(&name);

    if (tif.print(&decl, this->name.c_str(),
                  /*PRTYPE_TYPE |*/ PRTYPE_1LINE | PRTYPE_DEF | PRTYPE_SEMI)) {
      this->prototype = ConvertIdaString(decl);
    }
  }
}

void Function::ExportBody(func_t* func_p) {
  assert(func_p != nullptr);

  // FC_CALL_ENDS makes call instructions terminate basic blocks, matching the
  // Ghidra SimpleBlockModel so both backends produce the same block layout.
  qflow_chart_t flow_chart("", func_p, this->start_addr, func_p->end_ea,
                           FC_NOEXT | FC_CALL_ENDS);
  assert(!flow_chart.blocks.empty() &&
         "Cannot export body of an imported function");

  // If it has a body, the function should never be imported
  if (func_p->flags & FUNC_THUNK) {
    this->func_type = TYPE_THUNK;
  } else if (func_p->flags & FUNC_LIB) {
    this->func_type = TYPE_LIBRARY;
  } else {
    this->func_type = TYPE_NORMAL;
  }

  // If we have a thunk, it may be hard afterwards to detect the target
  // of the thunk function, so get it from here.
  // For most architecture, the call will already be identified to the
  // last instruction of the thunk (e.g. for ARM64, x86). However, in
  // ARM, we may have the pattern of ADD in PC. So we add the call here.
  // It will be deduplicated when the references will be sorted
  // afterwards. if (this->func_type == TYPE_THUNK) {
  //   ea_t indirect_jump = BADADDR;
  //   ea_t target = calc_thunk_func_target(func, &indirect_jump);
  //   if (indirect_jump == BADADDR) {
  //     const std::shared_ptr<Block> block = chunk->blocks.back();
  //     ReferenceHolder::GetInstance().emplace_back(
  //         InstructionInstance(chunk, block, block->instructions.size()
  //         - 1), target, REF_CALL);
  //   }
  // }

  /**
   * Check if the imports function are already exported
   * This is the case for ELF file but not PE
   */
  // TODO
  // if (import_manager.IsImport(this->start_addr)) {
  //   function.func_type = TYPE_IMPORTED;
  //   has_exported_imports = true;
  // }

#if IDA_SDK_VERSION < 850
  mutable_graph_t* graph = create_disasm_graph(this->start_addr);
#else
  interactive_graph_t* graph = create_disasm_graph(this->start_addr);
#endif

  // TODO(dm) ASK ida support to export this function
  // graph->create_orthogonal_layout();

  // TODO(dm) If called from command line, the graph is not rendered
  // TODO(dm) ASK Idasupport for a solution
  graph->create_tree_layout();

  bool graph_layout = true;
  if (graph == nullptr || graph->empty()) {
    QLOGW << absl::StrFormat(
        "Cannot export graph for function at address 0x%08x", this->start_addr);
    graph_layout = false;
  }

  // The disassembly graph follows IDA's default model (calls do not end a
  // block), so its nodes line up with a non-call-split flow chart rather than
  // `flow_chart`. Build that companion chart to recover each block's position
  // from the graph node that contains its start address.
  qflow_chart_t layout_chart;
  if (graph_layout) {
    layout_chart.create("", func_p, this->start_addr, func_p->end_ea, FC_NOEXT);
    assert(layout_chart.node_qty() == graph->node_qty());
  }

  const int n = flow_chart.node_qty();

  // Fold every block reached purely by fall-through back into its predecessor
  // so boundaries remain only at flow targets, chunk entries and unreachable
  // heads -- the Ghidra SimpleBlockModel layout rather than IDA's finer one.
  std::vector<int> merge_into(n, -1);
  for (int i = 0; i < n; ++i) {
    const qbasic_block_t& block = flow_chart.blocks[i];
    if (block.pred.size() != 1)
      continue;
    int pred = block.pred[0];
    const qbasic_block_t& pred_block = flow_chart.blocks[pred];
    if (pred_block.end_ea != block.start_ea)
      continue;
    ea_t last = prev_head(pred_block.end_ea, pred_block.start_ea);
    if (last != BADADDR && EndsWithFallthroughOnly(last, block.start_ea))
      merge_into[i] = pred;
  }

  std::vector<int> root(n);
  std::vector<bool> is_predecessor(n, false);
  for (int i = 0; i < n; ++i) {
    int r = i;
    while (merge_into[r] != -1)
      r = merge_into[r];
    root[i] = r;
    if (merge_into[i] != -1)
      is_predecessor[merge_into[i]] = true;
  }

  std::vector<int> out_index(n, -1);
  std::vector<int> terminal(n, -1);
  int out_qty = 0;
  for (int i = 0; i < n; ++i) {
    if (root[i] == i)
      out_index[i] = out_qty++;
    if (!is_predecessor[i])
      terminal[root[i]] = i;
  }

  this->blocks.reserve(out_qty);
  for (int i = 0; i < n; ++i) {
    if (root[i] != i)
      continue;
    const qbasic_block_t& head = flow_chart.blocks[i];
    const qbasic_block_t& tail = flow_chart.blocks[terminal[i]];

    assert(head.start_ea != BADADDR && tail.end_ea != BADADDR &&
           head.start_ea < tail.end_ea);

    Block tmp_block(head.start_ea, tail.end_ea,
                    RetrieveBlockType(flow_chart.calc_block_type(terminal[i])));

    int node = graph_layout ? NodeContaining(layout_chart, head.start_ea) : -1;
    if (node >= 0) {
      const point_t& node_point = graph->nodes[node].center();
      Position pos{Quokka_Function_Position_PositionType_CENTER, node_point.x,
                   node_point.y};
      this->blocks.push_back({std::move(tmp_block), std::move(pos)});
    } else {
      this->blocks.push_back({std::move(tmp_block), std::nullopt});
    }
  }

  for (int i = 0; i < n; ++i) {
    if (root[i] != i)
      continue;
    int src = out_index[i];
    std::vector<int> targets;
    for (int succ : flow_chart.blocks[terminal[i]].succ) {
      int dst = out_index[root[succ]];
      if (dst != src &&
          std::find(targets.begin(), targets.end(), dst) == targets.end())
        targets.push_back(dst);
    }
    Quokka::EdgeType edge_type = GetEdgeType(targets.size());
    for (int dst : targets)
      this->edges.emplace_back(edge_type, src, dst);
  }

  // If exporting decompiled code is enabled export function decompiled code
  if (Settings::GetInstance().ExportDecompiledCode()) {
    ExportDecompiledFunction(func_p);
  }
}

void Function::ExportDecompiledFunction(func_t* func_p) {
#ifdef HAS_HEXRAYS
  hexrays_failure_t hf;
  cfuncptr_t cfunc = decompile_func(func_p, &hf);
  qstring decompiled_s;
  qstring_printer_t qp(cfunc, decompiled_s, false);

  // Error codes are documented in:
  // https://cpp.docs.hex-rays.com/group___m_e_r_r__.html#ga124713999eb84ddba531f5c2e9eedcab
  if (hf.code == MERR_OK && cfunc != nullptr) {
    // Print the decompiled code into qstring
    cfunc->print_func(qp);

    // Store the decompiled code into protobuf string
    this->decompiled_code = decompiled_s.c_str();
  } else if (hf.code == MERR_LICENSE) {
    QLOGI << "Hex-Rays license not available, cannot export "
             "decompiled code. Disable export.";
    Settings::GetInstance().SetExportDecompiledCode(false);
  } else if (hf.code == MERR_EXTERN) {
    // do not print anything as extern functions do not have a body
  } else {
    QLOGI << absl::StrFormat(
        "Decompilation failed for function %s at "
        "address 0x%a (%s)",
        this->name, this->start_addr, hf.desc().c_str());
  }
#else
  assert(
      false &&
      "This code should not be reachable, check the preprocessor directives");
#endif
}

std::pair<std::vector<Function>, std::vector<std::pair<ea_t, ea_t>>>
ExportFunctions() {
  bool export_instructions = Settings::GetInstance().ExportInstructions();

  /* Allocate enough space from the start */
  std::vector<Function> functions;
  functions.reserve(get_func_qty());
  std::vector<std::pair<ea_t, ea_t>> chunks;

  // Comments& comments = Comments::GetInstance();
  const ImportManager& import_manager = ImportManager::GetInstance();

  /**
   * We want to iterate over every function in the binary.
   * However, in some cases, the first function is at address 0 which is
   * also the min_ea. Thus, we first check if there is a function at
   * min_ea and if not, we get the next one.
   */
  ea_t begin_addr = inf_get_min_ea();
  func_t* func = get_func(begin_addr);
  if (func == nullptr) {
    func = get_next_func(begin_addr);
  }

  bool has_exported_imports = false;
  for (; func != nullptr; func = get_next_func(func->start_ea)) {
    assert(is_func_entry(func) &&
           "Impossible! Found a func_t that is not an entry");

    // Do not export imported functions right now.
    // We find them while iterating with get_next_func on ELF binaries but
    // not on PEs
    if (import_manager.IsImport(func->start_ea))
      continue;

    // Create the function and increase the ref counter of the segment
    functions.emplace_back(func).segment->ref_count++;

    // TODO
    if (export_instructions) {
      // Export basic blocks with instructions and operands
    } else {
      // Export only basic blocks
    }

    // Export also comments
    // GetFunctionComments(comments, func,
    // std::make_shared<Function>(function));

    // Push the head chunk and the tails chunks
    chunks.push_back({func->start_ea, func->end_ea});
    for (int i = 0; i < func->tailqty; ++i)
      chunks.push_back({func->tails[i].start_ea, func->tails[i].end_ea});
  }

  // Export imported functions
  for (auto const& [address, import] : import_manager.imports) {
    functions.emplace_back(address, import.name).segment->ref_count++;
    chunks.emplace_back(address, address + get_item_size(address));
  }

  // Build set of exported addresses from the entry points table
  const size_t entry_count = get_entry_qty();
  absl::flat_hash_set<ea_t> exported_addrs;
  exported_addrs.reserve(entry_count);
  for (size_t i = 0; i < entry_count; ++i) {
    ea_t addr = get_entry(get_entry_ordinal(i));
    if (addr != BADADDR)
      exported_addrs.insert(addr);
  }

  // Mark functions that have an exported symbol
  for (auto& f : functions)
    if (exported_addrs.contains(f.start_addr))
      f.is_exported = true;

  // Chunks must be sorted
  std::sort(chunks.begin(), chunks.end());

  return {std::move(functions), std::move(chunks)};
}

}  // namespace quokka
