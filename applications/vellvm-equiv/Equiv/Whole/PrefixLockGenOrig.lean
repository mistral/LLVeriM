import Equiv.Whole.PrefixLockGenTop
import Equiv.Whole.PrefixLockWalk1Wire

/-!
# The original instance of `prefixLock_gen` (lock layer)

At `Kp := Kept`, `J := Exact3`, `Ctx := fun _ _ _ => True` the `_gen` names are:

* `invXJ_exact3 : InvXJ Exact3 = InvX` (`Exact3`'s three conjuncts, re-associated);
* `r_F4XJ_exact3`, `logKXJ_exact3`, `callSimXJ_exact3`, `resumeOKJ_exact3`, `lkJ_exact3`: the same
  for `R_F4X`, `logKX`, `CallSimX`, `ResumeOK` and `Lk`. `logKXJ`'s third conjunct (`J` across the
  return step out of `y`) follows from `logKX` by `exact3_resume`. `r_F4X_iff_J` and `lk_iff_J` are
  the pointwise forms;
* `leg_*_gen_orig : leg_*_gen_stmt Kept Exact3 = leg_*_stmt`, so the legs are the `_gen` legs
  at the original instance, and conversely;
* the four `J`-specific inputs at the original instance: `keptBad4_kept` (`kept_bad4`),
  `ctxLock_true`, `walkJ_orig` (`walkStep4X1_wired`) and `convJ_orig` (`converse4`); `walkJ_orig_os`
  (`walkStep4X1Os_wired`) is the walk at `MidBlockF4Os` that `prefixLock_gen_stmt` takes;
* `prefixLock_of_gen`: `prefixLock_stmt` (unchanged) from `prefixLock_gen` at the original instance
  (`exactThread_orig`), with leg R's N5 premise `RetResumeN5` as its only hypothesis.
-/

namespace Equiv.Whole.PrefixLockGenOrig

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VCaller)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.UBFreeF4 (Kept Setting)
open Equiv.Whole.UBFreeF4Converse4 (Exact3)
open Equiv.Whole.PrefixLockGen
open LLVM2Lean.IR (Module)
open FVM (Orc)

set_option autoImplicit false

/-! ## The lock invariant at `J := Exact3` -/

/-- `InvXJ Exact3` is `InvX` (`Exact3`'s conjuncts re-associated). -/
theorem invXJ_exact3 : InvXJ Exact3 = Equiv.Whole.UBFreePrefixLockProofF4.InvX := by
  funext q genv μ d x cl ρ mem
  simp only [InvXJ, Equiv.Whole.UBFreePrefixLockProofF4.InvX, Exact3, and_assoc]

theorem r_F4XJ_exact3 : R_F4XJ Exact3 = Equiv.Whole.UBFreePrefixLockProofF4.R_F4X := by
  funext q ws m F genv o μ x cv cl
  unfold R_F4XJ Equiv.Whole.UBFreePrefixLockProofF4.R_F4X
  rw [invXJ_exact3]

/-- `logKXJ Exact3` is `logKX`: its third conjunct is `exact3_resume` at the same map. -/
theorem logKXJ_exact3 : logKXJ Exact3 = Equiv.Whole.PrefixLockInvXFrame.logKX := by
  funext q F μ y mem
  apply propext
  simp only [logKXJ, Equiv.Whole.PrefixLockInvXFrame.logKX]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, fun _ hS hc _ =>
      Equiv.Whole.PrefixLockInvXFrame.exact3_resume hS hc (MemMap.Le.refl _) ⟨h1, h2⟩⟩

theorem callSimXJ_exact3 : CallSimXJ Exact3 = Equiv.Whole.PrefixLockL4.CallSimX := by
  funext q ws m F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL
  unfold CallSimXJ Equiv.Whole.PrefixLockL4.CallSimX
  rw [logKXJ_exact3, r_F4XJ_exact3]

theorem resumeOKJ_exact3_iff {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} :
    ∀ {cs : List VCaller} {μ : MemMap} {z : VPos} {sv0 : FusedS} {dt0 : dtyp} {sl0 : LLVM2Lean.IR.St}
      {K : Equiv.Whole.PrefixLockL4.KL},
    ResumeOKJ Exact3 q ws m F genv o μ z cs sv0 dt0 sl0 K ↔
      Equiv.Whole.PrefixLockL4.ResumeOK q ws m F genv o μ z cs sv0 dt0 sl0 K
  | [], _, _, _, _, _, _ => by simp [ResumeOKJ, Equiv.Whole.PrefixLockL4.ResumeOK]
  | _ :: cs, _, _, _, _, _, _ => by
    simp only [ResumeOKJ, Equiv.Whole.PrefixLockL4.ResumeOK]
    rw [callSimXJ_exact3]
    simp only [resumeOKJ_exact3_iff (cs := cs)]

theorem resumeOKJ_exact3 : ResumeOKJ Exact3 = Equiv.Whole.PrefixLockL4.ResumeOK := by
  funext q ws m F genv o μ z cs sv0 dt0 sl0 K
  exact propext resumeOKJ_exact3_iff

theorem lkJ_exact3 : LkJ Exact3 = Equiv.Whole.PrefixLockL4.Lk := by
  funext q ws m F genv o f args z
  unfold LkJ Equiv.Whole.PrefixLockL4.Lk
  rw [r_F4XJ_exact3, resumeOKJ_exact3]

/-- **`R_F4X` transport** (`r_F4X_iff_J`). -/
theorem r_F4X_iff_J {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} :
    R_F4XJ Exact3 q ws m F genv o μ x cv cl ↔
      Equiv.Whole.UBFreePrefixLockProofF4.R_F4X q ws m F genv o μ x cv cl := by
  rw [r_F4XJ_exact3]

/-- **`Lk` transport** (`lk_iff_J`). -/
theorem lk_iff_J {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab} {genv : rmap dvalue}
    {o : Orc} {f : LLVM2Lean.IR.FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)} {z : VPos} :
    LkJ Exact3 q ws m F genv o f args z ↔ Equiv.Whole.PrefixLockL4.Lk q ws m F genv o f args z := by
  rw [lkJ_exact3]

theorem legCtxK_kept : LegCtxK Kept = Equiv.Whole.PrefixLockL4.LegCtx := rfl

/-! ## The legs: the landed `leg_*_stmt` are the `_gen` legs at `(Kept, Exact3)` -/

theorem leg_entry_gen_orig :
    leg_entry_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_entry_stmt := by
  unfold leg_entry_gen_stmt Equiv.Whole.PrefixLockL4.leg_entry_stmt
  rw [lkJ_exact3, legCtxK_kept]

theorem leg_instr_gen_orig :
    leg_instr_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_instr_stmt := by
  unfold leg_instr_gen_stmt Equiv.Whole.PrefixLockL4.leg_instr_stmt
  rw [lkJ_exact3, legCtxK_kept]

theorem leg_jump_gen_orig :
    leg_jump_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_jump_stmt := by
  unfold leg_jump_gen_stmt Equiv.Whole.PrefixLockL4.leg_jump_stmt
  rw [lkJ_exact3, legCtxK_kept]

theorem leg_call_gen_orig :
    leg_call_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_call_stmt := by
  unfold leg_call_gen_stmt Equiv.Whole.PrefixLockL4.leg_call_stmt
  rw [lkJ_exact3, legCtxK_kept]

theorem leg_ret_gen_orig :
    leg_ret_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_ret_stmt := by
  unfold leg_ret_gen_stmt Equiv.Whole.PrefixLockL4.leg_ret_stmt
  rw [lkJ_exact3, legCtxK_kept]

theorem leg_lib_gen_orig :
    leg_lib_gen_stmt Kept Exact3 = Equiv.Whole.PrefixLockL4.leg_lib_stmt := by
  unfold leg_lib_gen_stmt Equiv.Whole.PrefixLockL4.leg_lib_stmt
  rw [lkJ_exact3, legCtxK_kept]

/-! ## The four `J`-specific inputs at the original instance -/

theorem keptBad4_kept : KeptBad4 Kept :=
  fun _ hK _ _ hx hb => Equiv.Whole.UBFreePrefixLockProofF4.kept_bad4 hK hx hb

theorem ctxLock_true : CtxLock Kept (fun _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ => trivial

/-- `WalkJ_stmt` at the original instance is `walkStep4X1_wired`. -/
theorem walkJ_orig : WalkJ_stmt Kept Exact3 (fun _ _ _ => True) := by
  intro p m file ws F genv o hS hK hcw μ x w d cv cl _ hH hSeg hG hGL hLib hM i c hcode hnc hLO
  rw [invXJ_exact3] at hM ⊢
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  exact Equiv.Whole.PrefixLockWalk1Wire.walkStep4X1_wired _ ws m F genv o hcw hD hLm hH hSeg hG hGL
    hLib (Equiv.Whole.UBFreeF4Converse4.allocSzOk_lower hS.1 hK.2.2.2.2.2.1) hM i c hcode hnc hLO

/-- **`WalkJOs_stmt` at the original instance** is `walkStep4X1Os_wired`:
`walkJ_orig` at `MidBlockF4Os`. -/
theorem walkJ_orig_os : WalkJOs_stmt Kept Exact3 (fun _ _ _ => True) := by
  intro p m file ws F genv o hS hK hcw μ x w d cv cl _ hH hSeg hG hGL hLib hM i c hcode hnc hLO
  rw [invXJ_exact3] at hM ⊢
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  exact Equiv.Whole.PrefixLockWalk1Wire.walkStep4X1Os_wired _ ws m F genv o hcw hD hLm hH hSeg hG hGL
    hLib (Equiv.Whole.UBFreeF4Converse4.allocSzOk_lower hS.1 hK.2.2.2.2.2.1) hM i c hcode hnc hLO

/-- `ConvJ_stmt` at the original instance is `converse4`. -/
theorem convJ_orig : ConvJ_stmt Kept Exact3 := by
  intro p m file ws F genv o hS _ hcw μ x w d cv cl hH hSeg hG hGL hLib hM hb hr hir
  rw [invXJ_exact3] at hM
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  exact Equiv.Whole.UBFreeF4Converse4.converse4 _ ws m F genv o hcw hD hLm hH hSeg hG hGL hLib hM
    hb hr hir

/-! ## The top -/

/-- **`prefixLock_stmt` from `prefixLock_gen`** at `Kp := Kept`, `J := Exact3`,
`Ctx := fun _ _ _ => True` (`exactThread_orig`). The statement is the landed one, unchanged;
`prefixLockK_stmt Kept` is it by `rfl` (`prefixLockK_kept`). -/
theorem prefixLock_of_gen
    (hN5 : ∀ p m file, Setting p m file → ∀ F, Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) :
    Equiv.Whole.UBFreePrefixLockF4.prefixLock_stmt :=
  prefixLock_gen Kept Exact3 (fun _ _ _ => True)
    (fun p F => Equiv.Whole.PrefixLockExactThread.exactThread_orig p F _)
    keptBad4_kept ctxLock_true walkJ_orig_os convJ_orig hN5

end Equiv.Whole.PrefixLockGenOrig
