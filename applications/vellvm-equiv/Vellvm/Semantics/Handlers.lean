/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Handlers.Local
import Vellvm.Semantics.Handlers.Global
import Vellvm.Semantics.Handlers.Stack
import Vellvm.Semantics.Handlers.Memory
import Vellvm.Semantics.Handlers.Draw
import Vellvm.Semantics.Handlers.Intrinsics

/-!
# The handlers (Rocq: `Vellvm.Semantics.Handlers`)

Rocq's file is `From Vellvm.Semantics.Handlers Require Export Local Global Stack Memory Draw
Intrinsics.`: here the six modules are imported, and their names exported to this namespace, so
that `open Vellvm.Semantics.Handlers` gives them all, as Rocq's `Require Import Handlers` does.
The names that several of the modules define (`E_trigger`, `F_trigger`, `G_trigger`) are, as in
Rocq, those of the last module that defines them, in Rocq's order (`Intrinsics`' `E_trigger` and
`F_trigger`, `Draw`'s `G_trigger`); the others are reached qualified (`Global.E_trigger`).
-/

namespace Vellvm.Semantics.Handlers

export Vellvm.Semantics.Handlers.Local (local_env handle_local debug_locals mk_debug_locals
  locals_set locals_get locals_object update_locals_ref handle_local_debug interp_local_h
  interp_local)

export Vellvm.Semantics.Handlers.Global (global_env handle_global debug_globals mk_debug_globals
  globals_set globals_get globals_object update_globals_ref handle_global_debug interp_global_h
  interp_global)

export Vellvm.Semantics.Handlers.Stack (stack_frame Build_stack_frame stack_vars stack_exc
  stack_loc stack debug_local_stack mk_debug_local_stack local_stack_set local_stack_get
  local_stack_push local_stack_pop local_stack_object handle_stack upd_local_sf handle_local_stack
  interp_local_stack_h interp_local_stack)

export Vellvm.Semantics.Handlers.Memory (handle_memory fresh_provenance pad_amount pad_to
  next_key_with_alignment memM_interp handle_intrinsic interp_memory_h interp_memory)

export Vellvm.Semantics.Handlers.Draw (handle_draw G_trigger interp_draw_h interp_draw)

export Vellvm.Semantics.Handlers.Intrinsics (handle_intrinsics E_trigger F_trigger
  interp_intrinsics_h interp_intrinsics)

end Vellvm.Semantics.Handlers
