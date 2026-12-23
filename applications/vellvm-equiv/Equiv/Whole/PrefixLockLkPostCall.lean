import Equiv.Whole.PrefixLockLkExamples
import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockCallStepX
import Equiv.Whole.ExamplesRunF1Recurse

/-!
# Rule 6 for layer 4's `Lk` after a call

`PrefixLockL4.Lk`, with its fact 3/4 resume stack `ResumeOK` inhabited at a
nonempty caller list by rule 6. `PrefixLockLkExamples` covers
`@main`'s entry, where `ResumeOK` is `True`.

* `recurse_lk_postcall`: at `recurse.ll` (corpus stage0/fidelity), every oracle `o`, there is a
  Vellvm position `x1` with **one caller** at which `Lk` holds. `x1` is the callee entry of `@main`'s
  first instruction `%r = call i32 @f(i32 1000)`, one `VStep4` after `@main`'s real entry
  (`recurse_lockAt_main0`). The pieces:
  - `R_F4X` at `x1` and the `CallSimX` data come from `call_step4_defX_alt4`
    (`PrefixLockCallStepX.CallAlt4`, `StepF3G`'s alternative 4 at `R_F4X`);
  - fact 2 moves across the call by `restL_call_resumeK'`, a restatement of
    `restL_call_resumeK`, with `GlueF3.callL_eqR`;
  - `ResumeOK` for the one caller: `xc := mainPos0`, `VSteps4.refl` in the callee's frame,
    `K := resumeK m o cl kL K0` where `K0` is the entry lock's continuation, and `ResumeOK [] = True`
    for `@main`'s own (empty) callers.
  Nothing is assumed: no local hypothesis stands in for `Lk`.
* `not_invX_withZeroHeap` (**mutation**): an `InvX` conjunct that the
  entry instances do not exercise is not vacuous. Any LLVM2Lean memory with one more live heap block
  of size `0` breaks `HeapAlivePos`, so `InvX` (hence `R_F4X`'s block invariant) fails there.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockLkPostCall

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (SegL SegV restL contL thenL entryL entryV callL)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt R_F4X)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK resumeK CallSimX)
open Equiv.Whole.PrefixLockCallStepX (CallAlt4 call_step4_defX_alt4)
open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Corr.FragmentExamples (recurseP lower_recurse corrP_recurse)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)
open Equiv.Whole.PrefixLockLkExamples (mainDef mainFn recurse_lockAt_main0)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxHeartbeats 1000000

theorem mainDef_eq : mainDef = Equiv.Whole.ExamplesRunF1Recurse.mDf := rfl

theorem inF4D_recurse : Equiv.Corr.f4frD? false recurseV = true := by
  have h := Equiv.Corr.lower_F4 recurseP FnF4Examples.inF4_recurse
  rw [lower_recurse] at h; exact h

theorem inF4L_recurse : Equiv.Corr.InF4L recurseM :=
  Equiv.Corr.inF4L_of_corrP (lower_recurse ▸ inF4D_recurse) FnF4Examples.inF4_recurse
    FnF4Examples.scalarParams_recurse corrP_recurse

/-- **Fact 2 across the call**, restating `UBFreePrefixLockCallRetL4.restL_call_resumeK`. -/
theorem restL_call_resumeK' (m : Module) (o : Orc) {cl : SegL} {g : FnId} {fng : Func}
    {vs : List Val} {tys : List Ty} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hL : ∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X))
    (n : Nat) (hc : callL m o g vs tys s1 = restL m o (entryL m o g fng vs s1 n))
    (K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St))
    (hK : ∀ e s, K (.error e, s) = .ret [] (.error e, s)) :
    restL m o cl >>= K = restL m o (GlueF4.entryL4 m o g fng vs s1 n) >>= resumeK m o cl kL K := by
  letI : Who := Who.main
  rw [GlueF4.restL_entryL4, ← hc]
  unfold restL
  rw [hL]
  unfold thenL callL
  simp only [bind_assoc]
  congr 1
  funext p
  obtain ⟨r, s2⟩ := p
  cases r with
  | ok r => simp only [resumeK, bind_assoc]
  | error e => simp [contL, resumeK, hK]

theorem recurse_lk_postcall (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (x1 : VPos),
      x1.callers.length = 1 ∧ Lk recurseV recurseW recurseM F genv o 1 (pure []) x1 := by
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, b0, hb0, -, -, -, -, hLock⟩ := recurse_lockAt_main0 o
  obtain ⟨μ, cv, cl, hR, evs, K, hK, hrun⟩ := hLock
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hR
  have hM := hAM.elim (fun hA => RelF4.atBlock_mid4 _ _ _ _ _ _ hH hA) id
  obtain ⟨-, -, -, md1, md2, md', -, hc0, -⟩ := Equiv.Whole.ExamplesRunF1Recurse.mfacts
  have hb : b0 = Equiv.Whole.ExamplesRunF1Recurse.mb0 := by
    have h2 := Equiv.Whole.ExamplesRunF1Recurse.mfacts.2.1
    rw [← Equiv.Whole.ExamplesRunF1Recurse.mfacts.1] at h2
    rw [mainDef_eq, h2] at hb0; exact (Option.some.inj hb0).symm
  subst hb
  have hcode : (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va).top.code =
      ((IId (Name (string% "r")), INSTR_Call ((DTYPE_Base (DTYPE_I 32)), EXP_Ident (ID_Global (Name (string% "f"))))
        [(((DTYPE_Base (DTYPE_I 32)), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] []), md1) ::
      [((IId (Name (string% "t")), INSTR_Op (OP_IBinop  ibinop.And (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))), md2)] := hc0
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel
  have hf : Name (string% "f") ∈ Equiv.Corr.defNamesD recurseV := by decide +kernel
  have hA := call_step4_defX_alt4 recurseV recurseW recurseM F _ o (S0 := GlueF4.VSteps4 recurseV F)
    (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun _ h => GlueF4.VSteps4.single h)
    (fun h => GlueF4.VSteps4.genv_eq h) corrWith_recurse inF4D_recurse inF4L_recurse hH hS hG hGLog hLib hM _ _ _ _ _ _ md1 _ hcode hni hf
  obtain ⟨dt', cc, fv', args, kV, st1, dfg, b0', g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
    hg, hok, hrn, hAr, hnr, hcl, hμ, x1, hSs, hlen, hlog, ⟨n, hR1⟩, hsim⟩ := hA
  have hlen1 : x1.callers.length = 1 := hlen
  obtain ⟨c, hc⟩ : ∃ c, x1.callers = [c] := List.length_eq_one_iff.mp hlen1
  refine ⟨F, _, x1, hlen1, μ1, _, GlueF4.entryL4 recurseM o g fng vs s1 n, evs,
    resumeK recurseM o cl kL K, hR1, fun e s => rfl, ?_, ?_⟩
  · rw [hrun, restL_call_resumeK' recurseM o hcl n (GlueF3.callL_eqR recurseM o n hg hok hrn hAr hnr) K hK]
  · rw [hc]
    exact ⟨μ, μ1, _, x1, cv, cl, dt', kV, st1, s1, kL, K, MemMap.Le.refl _, .refl _, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, rfl, rfl, rfl, hμ, hSs, hlog, rfl, hsim, rfl, hK, trivial⟩

/-! ## Mutation of an `InvX` conjunct -/

/-- A live heap (`malloc`) block of size `0`: `F4`'s `malloc` never makes one (`libArgsOk`). -/
def zeroHeap (fam : Fam) : BlockMeta :=
  { size := 0, align := 1, addr := 0, kind := .heap fam, live := .alive }

/-- LLVM2Lean's memory `mem` with one more block, a live zero-size heap block. -/
def withZeroHeap (mem : Mem) (fam : Fam) : Mem := { mem with blocks := mem.blocks.push (zeroHeap fam) }

/-- **Mutation.** Adding a live zero-size heap block to any LLVM2Lean memory breaks `InvX`'s
`HeapAlivePos` conjunct, so no lock position (`R_F4X`'s block invariant) holds at that memory: the
conjunct is not vacuous. -/
theorem not_invX_withZeroHeap (q : mcfg dtyp) (genv : rmap dvalue) (μ : MemMap) (d : VDef) (x : VPos)
    (cl : SegL) (ρ : Env) (mem : Mem) (fam : Fam) :
    ¬ Equiv.Whole.UBFreePrefixLockProofF4.InvX q genv μ d x cl ρ (withZeroHeap mem fam) := by
  rintro ⟨-, -, -, hH, -⟩
  have hm : (withZeroHeap mem fam).meta? mem.blocks.size = some (zeroHeap fam) := by
    simp [withZeroHeap, Mem.meta?]
  exact Nat.lt_irrefl 0 (hH _ _ fam hm rfl rfl)

end Equiv.Whole.PrefixLockLkPostCall
