import Equiv.Whole.FnF4Defs

/-!
# Function-level equivalence at F4, pointer parameters: definitions

`PtrCall`, `PtrArgsPinned` and their two lemmas are defined here so that the
proof (`FnF4PtrGlue.lean`) can import them and `FnF4Ptr.lean` can import the proof; the scalar
statements are in `FnF4Defs.lean`. The statements and their documentation are in `FnF4Ptr.lean`.
-/

namespace Equiv.Whole.FnF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A function with integer or pointer parameters: each parameter is an integer or a pointer (in
address space 0), the return type is an integer or a pointer, and it is not variadic.

The pointer-return case (`fn.ty.ret = .ptr 0`) has no instance under `InF4`: F4's `protoX` rejects a
non-`main` definition whose result type contains `ptr` (D-0001), so with `CorrP` no F4 module has such
an `fn`. It is sound but vacuous here, and deferred to F6 (`FnF4PtrRetExamples.not_inF4_ret`). -/
def PtrCall (fn : LLVM2Lean.IR.Func) : Prop :=
  (∀ t ∈ fn.ty.params, (∃ w, t = .int w) ∨ t = .ptr 0) ∧
    ((∃ w, fn.ty.ret = .int w) ∨ fn.ty.ret = .ptr 0) ∧ fn.ty.varargs = false

/-- **The pointer arguments pin a block**: no Vellvm argument is a wildcard pointer
`(a, none)`, and no LLVM2Lean argument is a `noprov` pointer. With `ArgsRelEntry`, a pointer
argument is then related by `PtrRel.alloc` or `PtrRel.nullBlock` (or is poison), the cases where the
two semantics access memory alike. The excluded pairs exist only in the call-entry relation: F4 has
no `inttoptr`, so no F4 caller makes a wildcard, and LLVM2Lean makes `⟨0, a⟩` from no integer with
`a ≠ 0`. On them Vellvm's wildcard reads whichever object is at its address while LLVM2Lean's pointer
must name a block (`FnF4PtrExamples.not_e1ok_rd_wild`). No whole program reaches them, so no
DIFFERENCES entry applies (`FnF4Ptr`'s module doc). -/
def PtrArgsPinned (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) : Prop :=
  (∀ d ∈ a, ∀ x : Z, d.2 ≠ DVALUE_Base (DVALUE_Pointer (x, none))) ∧
    ∀ v ∈ vs, ∀ x res sole st, v ≠ .ptr (.noprov x res sole st)

/-- Integer arguments are pinned (there is no pointer among them). -/
theorem ptrArgsPinned_of_ints {a : List (dtyp × dvalue)} {vs : List LLVM2Lean.IR.Val}
    (ha : ∀ d ∈ a, ∃ sz x, d.2 = DVALUE_Base (DVALUE_I sz x) ∨ d.2 = DVALUE_Base DVALUE_Poison)
    (hv : ∀ v ∈ vs, ∃ w x, v = .int w x) : PtrArgsPinned a vs := by
  refine ⟨fun d hd x h => ?_, fun v hvs x res sole st h => ?_⟩
  · obtain ⟨sz, y, hy | hy⟩ := ha d hd <;> rw [hy] at h <;> cases h
  · obtain ⟨w, y, rfl⟩ := hv v hvs; cases h

/-- The scalar calls are pointer calls. -/
theorem ptrCall_of_scalarCall {fn : LLVM2Lean.IR.Func} (h : ScalarCall fn) : PtrCall fn :=
  ⟨fun t ht => .inl (h.1 t ht), .inl h.2.1, h.2.2⟩

end Equiv.Whole.FnF4
