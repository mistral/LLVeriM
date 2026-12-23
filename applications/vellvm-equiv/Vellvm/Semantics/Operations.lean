/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.Operations.Gep
import Vellvm.Semantics.Operations.Select
import Vellvm.Semantics.Operations.Compare
import Vellvm.Semantics.Operations.Conversion
import Vellvm.Semantics.Operations.Freeze
import Vellvm.Semantics.MemoryBytes

/-!
# The operations of the semantics (Rocq: `Vellvm.Semantics.Operations`)

Rocq's file has no definitions: it is `From Vellvm Require Export Params Gep Select Compare
Conversion Freeze MemoryBytes`. Here it imports those modules, and Rocq's `Require Export` of the
five files of `Operations/` is the `export` of their definitions into this namespace, so that
`open Vellvm.Semantics.Operations` gives them all (`Params` and `MemoryBytes` keep their own
namespaces, opened as usual).

The closure's extracted module `Operations` (`coq_Falign`, `coq_Fplus`, `coq_Fmult`) is not this
file: it is Flocq's `Calc/Operations.v`, ported in `Flocq/Calc/Operations.lean`.
-/

namespace Vellvm.Semantics.Operations

export Vellvm.Semantics.Operations.Gep (gep_indexable sequential_stride gep_index_bits
  trunc_to_index gep_index gep_struct_field gep_steps_h gep_steps gep_offset in_signed_index_range
  in_unsigned_index_range gep_nusw_ok gep_nuw_ok gep_inbounds_null_ok gep_index_trunc_ok
  gep_trunc_violated gep_flags_violated handle_gep_ptr eval_gep)

export Vellvm.Semantics.Operations.Select (eval_select_base eval_select_base_dvalue eval_select)

export Vellvm.Semantics.Operations.Compare (is_icmp_operand eval_icmp_int_base ptr_to_addr
  eval_icmp_base eval_icmp)

export Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float convert_pure_base
  get_base_conversion_type get_vector_conversion_type convert_pure convert)

export Vellvm.Semantics.Operations.Freeze (freeze_bits freeze_mixed_bits freeze_base freeze)

end Vellvm.Semantics.Operations
