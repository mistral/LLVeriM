import Equiv.Whole.ArgvSealedOpDeepA
import Equiv.Whole.ArgvSealedOpDeepB
import Equiv.Whole.ArgvSealedOpDeepC
import Equiv.FragmentXExamples

/-!
# Rule 6 for `OpDeepAids`

`OpDeepAids p` is a premise of `argvSealed_step` (`ArgvSealedRunF6`).

* **Instance on a corpus program** (`opDeepAids_ptrAddr`): `ptraddr.ll` (`ptrtoint`, F6) meets it,
  by the assembly `opDeepAids`. The premise holds on every F6 program, so it is never vacuous.
* **Per-op instances** (the arm lemmas' premises are met, and their conclusion carries a real id):
  - `select_ptr`: `select i1 1, ptr P7, ptr P9` returns `P7`; its deep id `7` is the second
    operand's (`select_deep`).
  - `select_bv`: the same with `b8` values whose payload is a `BYTE_Pointer` chunk of `P7`. The id
    `7` is a *deep* id only: `RelF3.dvAids` of the result is `[]` (the `ser_aids_needs_noBV` case,
    option (A)).
* **Mutation** (`not_opDeep_invent`): an op result that carries an id no operand carries (the
  harness's `--mutate invent`: aid 1 added to a result) fails `OpDeepAids`' per-op
  conclusion. Here the operand is the integer `i64 0` of an `inttoptr`, and the claimed result is a
  pointer with provenance `[1]` (argv's id) instead of the wildcard.
-/

namespace Equiv.Whole.ArgvSealedOpDeepExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.AidsDeep

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: `ptraddr.ll` (`ptrtoint`, in F6 and not in F5) satisfies `OpDeepAids`. -/
theorem opDeepAids_ptrAddr : ArgvSealedF6.OpDeepAids Equiv.FragmentXExamples.ptrAddrP :=
  ArgvSealedF6.opDeepAids Equiv.FragmentXExamples.inF6_ptrAddr

/-- A pointer value with address `a` and the singleton provenance `[k]`. -/
abbrev pv (a : Z) (k : N) : dvalue := DVALUE_Base (DVALUE_Pointer (a, some [k]))

/-- A `b8` value whose payload is chunk `0` of the pointer `(a, [k])`. -/
abbrev bv (a : Z) (k : N) : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer (a, some [k]) 0))

/-- The `i1` condition `true`. -/
abbrev one1 : dvalue := DVALUE_Base (DVALUE_I 1 (Vellvm.Numeric.Integers.repr 1 1))

theorem sel_one (v1 v2 : dvalue) (dt : dtyp) :
    Vellvm.Semantics.Operations.Select.eval_select one1 dt v1 v2 = raise_ret v1 := by
  rfl

/-- **Per-op instance (pointer)**: `select_deep`'s premise holds on `select i1 1, P7, P9`, and the
result's id `7` is found in the selected operand. -/
theorem select_ptr :
    Vellvm.Semantics.Operations.Select.eval_select one1 (DTYPE_Base DTYPE_Pointer) (pv 16 7) (pv 32 9)
      = raise_ret (pv 16 7) ∧
    dvAidsDeep (pv 16 7) = [7] ∧
    (∀ k ∈ dvAidsDeep (pv 16 7), k ∈ dvAidsDeep (pv 16 7) ∨ k ∈ dvAidsDeep (pv 32 9)) :=
  ⟨sel_one _ _ _, rfl, ArgvSealedF6.select_deep (sel_one _ _ (DTYPE_Base DTYPE_Pointer))⟩

/-- **Per-op instance (byte payload)**: the same on `b8` values carrying `P7`'s chunk. Only the deep
id set sees `7`: `RelF3.dvAids` of the result is empty. -/
theorem select_bv :
    Vellvm.Semantics.Operations.Select.eval_select one1 (DTYPE_Base (DTYPE_B 8)) (bv 16 7) (bv 32 9)
      = raise_ret (bv 16 7) ∧
    dvAidsDeep (bv 16 7) = [7] ∧ Equiv.Whole.RelF3.dvAids (bv 16 7) = [] ∧
    (∀ k ∈ dvAidsDeep (bv 16 7), k ∈ dvAidsDeep (bv 16 7) ∨ k ∈ dvAidsDeep (bv 32 9)) :=
  ⟨sel_one _ _ _, rfl, rfl, ArgvSealedF6.select_deep (sel_one _ _ (DTYPE_Base (DTYPE_B 8)))⟩

/-- **Mutation**: a result that invents argv's id `1` from the integer operand `i64 0` (an
`inttoptr` claimed to return `(0, [1])` instead of the wildcard) breaks `OpDeepAids`' per-op
conclusion: no operand value carries `1`. -/
theorem not_opDeep_invent :
    ¬ ∀ k ∈ dvAidsDeep (pv 0 1),
      ∃ w ∈ [DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 0))], k ∈ dvAidsDeep w := by
  intro h
  obtain ⟨w, hw, hk⟩ := h 1 (by simp [dvAidsDeep, Equiv.Bridge.VPtr.aid?])
  simp at hw; subst hw; simp [dvAidsDeep] at hk

end Equiv.Whole.ArgvSealedOpDeepExamples
