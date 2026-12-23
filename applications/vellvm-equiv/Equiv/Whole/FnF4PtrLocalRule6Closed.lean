import Equiv.Whole.FnF4PtrLocalRule6
import Equiv.Whole.FnF4PtrLocalProof

/-!
# `fn_call_ptr_local.ll`: rule 6 at the conclusion, without hypotheses

`conclusion_local` is `FnF4PtrLocalRule6.conclusion_local_closed` with its hypothesis
`H : equiv_F4_call_ptr_local_stmt` discharged by `FnF4PtrLocalProof.equiv_F4_call_ptr_local`: at
`@main`'s `@wr9(%p)` call (`%p` is `@main`'s alloca), Vellvm's callee run observes `.ret 9` and
LLVM2Lean's call agrees with it under `CallRet μ i32`. The premise-keeping mutation (9 vs 7) is
`FnF4PtrLocalObs.not_conclusion_local_7`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.FnF4PtrLocalRule6Closed

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.FnF4PtrLocal (PtrCallSite runVCallAt)
open Equiv.Whole.FnF4 (CallRet)
open Equiv.Whole.GlueF1 (callL)
open Equiv.Whole.FnF4PtrLocalExamples Equiv.Whole.FnF4PtrLocalSiteExamples
open Equiv.Whole.RunHypF3Reach (i32)
open Equiv.Whole.FnF4PtrExamples (vI)
open Equiv.Whole.FnF4PtrLocalObs (pvA)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **Rule 6, conclusion instance, closed**: at the closed pointer call site, Vellvm observes
`.ret 9` and LLVM2Lean's call agrees with it. No hypotheses.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem conclusion_local :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 9))) ∧
      Equiv.Agree (CallRet μ i32) (.fin {} (.ret (vI 9))) (Equiv.ObsL (callL localM FVM.Orc.zero g vs tys s1)) :=
  Equiv.Whole.FnF4PtrLocalRule6.conclusion_local_closed
    Equiv.Whole.FnF4PtrLocalProof.equiv_F4_call_ptr_local

end Equiv.Whole.FnF4PtrLocalRule6Closed
