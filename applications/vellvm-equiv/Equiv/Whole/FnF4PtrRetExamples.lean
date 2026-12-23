import Equiv.Whole.FnF4PtrExamples

/-!
# The pointer return of `PtrCall` has no F4 instance

`PtrCall` (`FnF4Ptr`) allows `ptr` as the return type (`fn.ty.ret = .ptr 0`), and the conclusions
of `equiv_F4_call_ptr` / `equiv_F4_call_ptr_mem` relate returned values by `ValRel μ.ι dt` at an
extension `μ` of the entry map, pointers included. Rule 6 asks for an instance of each case. This
file records that the pointer-return case has none in F4: the disjunct is sound but **vacuous** under
`hp : InF4 p`.

**Why.** F4's decider rejects every non-`main` definition whose result type contains `ptr`:
`FragmentX.protoX k` (`k < 6`) requires `!hasPtr r` (D-0001: a pointer-valued result is F6's). With
`hc : CorrP p m`, the LLVM2Lean function `fn` at `fnIdx m f` has `fn.ty.ret = .ptr 0` only if the
Vellvm definition returns `ptr`, which `InF4 p` excludes. So the case is deferred to F6.

**The witness.** `data/fn-call/fn_call_ptr_ret.ll` (Vellvm's run of `@main` gives `i32 5`): `@id(ptr %p)` returns `%p`, `@ld(ptr %p)` loads, and `@main`
calls `@ld(@id(@g))`. LLVM2Lean's `@id` is a `PtrCall` with a `ptr` return (`ptrCall_ret_id`), and its
call on `@g` returns `@g`'s pointer (`run_id_g_zero`, kernel). But the program is not in F4
(`not_inF4_ret`, kernel), so no premise set of `equiv_F4_call_ptr` contains it.
-/

namespace Equiv.Whole.FnF4PtrRetExamples

open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Whole.FnF4PtrExamples (lG)

set_option autoImplicit false

/-- `fn_call_ptr_ret.ll` (Vellvm). -/
def retP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_ptr_ret.ll.v.ast"
/-- `fn_call_ptr_ret.ll` (LLVM2Lean). -/
def retM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_ptr_ret.ll"

/-- **The vacuity**: a program with a `ptr`-returning definition is not in F4 (`protoX`, D-0001). -/
theorem not_inF4_ret : ¬ Equiv.Fragment.InF4 retP := by
  unfold Equiv.Fragment.InF4; decide +kernel

theorem fnIdx_ret_id : fnIdx retM "id" = some 0 := by decide +kernel

/-- LLVM2Lean's `@id` is a `PtrCall` with a `ptr` return: the disjunct is reachable on the
LLVM2Lean side, and only `InF4` excludes it. -/
theorem ptrCall_ret_id : ∃ fn, retM.funcs[0]? = some fn ∧ PtrCall fn ∧ fn.ty.ret = .ptr 0 := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, retM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.ptr 0], .ptr 0, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_, by rw [hty]⟩
  unfold PtrCall; rw [hty]
  exact ⟨by simp, .inr rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@id(@g)` at `Orc.zero` returns `@g`'s pointer (kernel). -/
theorem run_id_g_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} retM 0 [lG] FVM.Orc.zero = .ret evs (.ok (.ret lG), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

end Equiv.Whole.FnF4PtrRetExamples
