import Equiv.Whole.FnF4PtrLocalObs
import Equiv.Whole.FnF4PtrLocalKept

/-!
# `fn_call_ptr_local.ll`: rule 6 at the closed instance, `Kept` discharged

* `kept_local'`: `Kept localP`, with `MemBound4` and `AccessInRange64` from
  `FnF4PtrLocalKept` and the other five conjuncts from `FnF4PtrLocalProofExamples.kept_local`.
* `legCtx_local'`: `LegCtx` at the closed instance, unconditional.
* `conclusion_local_closed`: given only the theorem `H : equiv_F4_call_ptr_local_stmt`, at the
  closed pointer call site Vellvm observes `.ret 9` and
  LLVM2Lean's call agrees with it. `UBFreeL` is `ubfreeL_local` and `Kept` is `kept_local'`.
* The mutation (9 → 7, premises kept) is `FnF4PtrLocalObs.not_conclusion_local_7`. It needs neither
  `H` nor `Kept`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.FnF4PtrLocalRule6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.UBFreeF4 (Kept)
open Equiv.Whole.PrefixLockL4 (LegCtx)
open Equiv.Whole.FnF4PtrLocal (PtrCallSite runVCallAt equiv_F4_call_ptr_local_stmt)
open Equiv.Whole.FnF4 (CallRet)
open Equiv.Whole.GlueF1 (callL)
open Equiv.Whole.FnF4PtrLocalExamples Equiv.Whole.FnF4PtrLocalSiteExamples
open Equiv.Whole.RunHypF3Reach (i32)
open Equiv.Whole.FnF4PtrExamples (vI)
open Equiv.Whole.FnF4PtrLocalObs (pvA conclusion_local_obs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- `Kept localP`, all seven conjuncts closed.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem kept_local' : Kept localP :=
  Equiv.Whole.FnF4PtrLocalProofExamples.kept_local
    Equiv.Whole.FnF4PtrLocalKept.memBound4_local Equiv.Whole.FnF4PtrLocalKept.accessInRange64_local

/-- `LegCtx` at the closed instance, unconditional.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem legCtx_local' :
    LegCtx localP localM Equiv.Whole.FnF4PtrLocalProofExamples.file localW FVM.Orc.zero 2 (pure []) :=
  Equiv.Whole.FnF4PtrLocalProofExamples.legCtx_local kept_local'

/-- **Rule 6, conclusion instance**: from the theorem alone, LLVM2Lean's call at the closed pointer
call site agrees with Vellvm's observation `.ret 9`. -/
theorem conclusion_local_closed (H : equiv_F4_call_ptr_local_stmt) :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 9))) ∧
      Equiv.Agree (CallRet μ i32) (.fin {} (.ret (vI 9))) (Equiv.ObsL (callL localM FVM.Orc.zero g vs tys s1)) :=
  conclusion_local_obs H kept_local'

end Equiv.Whole.FnF4PtrLocalRule6
