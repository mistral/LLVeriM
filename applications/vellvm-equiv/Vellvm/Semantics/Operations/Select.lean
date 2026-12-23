/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.DynamicValues

/-!
# The `select` instruction (Rocq: `Vellvm.Semantics.Operations.Select`)

Ported literally, in the source order.

Notes on the port:
* `Section Select` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`.
* Rocq's numeral `1` in the pattern `DVALUE_I 1 i` is the constructor `xH`; `@Integers.unsigned 1`
  is `Integers.unsigned 1`. Rocq's `fun '(v1, v2) => …` is `fun (v1, v2) => …`, `List.combine` is
  `List.zip`, `repeat x n` is `List.replicate n x`.
* `eval_select_base` is not in the closure (nothing calls it); it is ported with its file.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Operations.Select

open Vellvm.Numeric
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Utils.ListUtil (map_monad vec_loop)

section Select

variable [Pa : Params]

def eval_select_base (cnd : dvalue_base) (v1 v2 : dvalue_base) : EOU dvalue_base :=
  match cnd with
  | DVALUE_Poison => pure DVALUE_Poison
  | DVALUE_I xH i =>
      if Z.eqb (Integers.unsigned 1 i) 1
      then pure v1
      else pure v2
  | _ => raise_error (string% "eval_select_base: ill-typed select.")

def eval_select_base_dvalue (cnd : dvalue_base) (v1 v2 : dvalue) : EOU dvalue :=
  match cnd with
  | DVALUE_Poison => pure (DVALUE_Base DVALUE_Poison)
  | DVALUE_I xH i =>
      if Z.eqb (Integers.unsigned 1 i) 1
      then pure v1
      else pure v2
  | _ => raise_error (string% "eval_select_base_dvalue: ill-typed select.")

/-- `v_t` is the type of `v1`, `v2` and the result. A poison condition gives poison *at that
type* (`poison_of_dtyp`), which matters when a scalar condition selects between aggregates. -/
def eval_select (cnd : dvalue) (v_t : dtyp) (v1 v2 : dvalue) : EOU dvalue :=
  match cnd with
  | DVALUE_Base DVALUE_Poison => pure (poison_of_dtyp v_t)
  | DVALUE_Base cnd' => eval_select_base_dvalue cnd' v1 v2
  | DVALUE_Array true conds =>
      match v_t with
      | DTYPE_Array true sz t => do
          let conds' ← map_monad dvalue_to_dvalue_base conds
          match v1, v2 with
          | DVALUE_Array true elts1, DVALUE_Array true elts2 =>
              (canonicalize_agg v_t) <$>
                (vec_loop (fun c => fun (v1, v2) => eval_select_base_dvalue c v1 v2)
                   (List.zip conds' (List.zip elts1 elts2)))
          | DVALUE_Base DVALUE_Poison, DVALUE_Array true ys =>
              (canonicalize_agg v_t) <$>
                (vec_loop (fun c => fun (v1, v2) => eval_select_base_dvalue c v1 v2)
                   (List.zip conds'
                     (List.zip (List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison)) ys)))
          | DVALUE_Array true xs, DVALUE_Base DVALUE_Poison =>
              (canonicalize_agg v_t) <$>
                (vec_loop (fun c => fun (v1, v2) => eval_select_base_dvalue c v1 v2)
                   (List.zip conds'
                     (List.zip xs (List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison)))))
          | DVALUE_Base DVALUE_Poison, DVALUE_Base DVALUE_Poison =>
              pure (DVALUE_Base DVALUE_Poison)
          | _, _ => raise_error (string% "eval_select: non-vector argument values")
      | _ => raise_error (string% "eval_select: ill-typed select.")
  | _ => raise_error (string% "eval_select: ill-typed select.")

end Select

end Vellvm.Semantics.Operations.Select
