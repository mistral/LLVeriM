import Equiv.Whole.PrefixLockRetSpec
import Equiv.Whole.PrefixLockRetLeg
import Equiv.Whole.PrefixLockNoInvoke
import Equiv.Whole.PrefixLockCallSideKV
import Equiv.Whole.PrefixLockCallArity

/-!
# Layer 4: `RetResumeN5` discharged

Leg R (`PrefixLockRetLeg.leg_ret`) takes `RetResumeN5` as a named premise; this file proves it for
every program in the setting, by the following chain:

1. `frame_decomp`: the `Reach4` position `x` with callers `c :: cs` was reached through the
   `VStep.call` that pushed `c`, at a `Reach4` position `y`, then the callee's frame run to `x`;
2. `callSide_reach4` at `y` and along the frame run: the callee's side conditions (F2);
3. `frame_callSpec`: the callee's output-tolerant specification `CallSpecOut` from `c.st` (F1);
4. `pinned_callData`: the call data of `CallerSim`'s pinned site are the pushing call's;
5. `callerSim_ret_runsTo_out`: the two continuations resume to the same state.

`leg_ret_of_setting` is leg R with no premise left. `callSide_reach4` (item 2) is closed in
this file, from `PrefixLockCallSide.callSide_reach4_of` and its three inputs.
-/

namespace Equiv.Whole.PrefixLockRetResume

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VCaller RunsTo)
open Equiv.Whole.GlueF4 (Reach4 VStep4 VSteps4)
open Equiv.Whole.PrefixLockRetSpec

set_option autoImplicit false

/-- **The side conditions hold on F4's run** (where `hside` and the outer
call's `hchk`/`hcc`/`hra`/`hpa`/`hfa`/`hlen` come from). At a `Reach4` position of a program in the
setting, a call head is F4 code (`callOkD4`), its walk meets one call node
(`nwalkOneCall_of_okD4`), so every `CallPrem` is the real call's (`vstep_call_real`), whose callee
satisfies the conditions as in `RelF4.call_step4_def` (`callee_of_site`, `ArgsRel.attrs`).
`PrefixLockCallSide.callSide_reach4_of` applied to `CallPremState.callPrem_state` (`S1At`),
`PrefixLockCallArity.callArity_reach4` (`ArityAt`) and `PrefixLockCallSideKV.kVAt` (`KVAt`). -/
theorem _root_.Equiv.Whole.PrefixLockRetSpec.callSide_reach4 {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} {file : String}
    {ws : List Equiv.Corr.FnWit} (hs : Equiv.Whole.UBFreeF4.Setting p m file)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) {F : FTab} {x : VPos}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) : CallSide (Equiv.Corr.lower p) F x := by
  exact Equiv.Whole.PrefixLockCallSide.callSide_reach4_of
    (fun hs _ _ _ _ _ _ _ _ _ _ hx hc hi hP =>
      Equiv.Whole.CallPremState.callPrem_state hs hx hc hi hP)
    (fun hs hC _ _ hx _ _ _ _ _ _ _ _ _ hc hi hP hfv hdm hl =>
      Equiv.Whole.PrefixLockCallArity.callArity_reach4 hs hC hx hc hi hP hfv hdm hl)
    (Equiv.Whole.PrefixLockCallSideKV.kVAt p m file) hs hC hx

/-- A frame run is a `VSteps4` run. -/
theorem frameSteps_toVSteps4 {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {x y : VPos}
    (h : FrameSteps q F cs x y) : VSteps4 q F x y := by
  induction h with
  | refl => exact .refl _
  | step h1 _ _ ih => exact .step h1 ih

/-- **Every `Reach4` position's global environment satisfies `LibTable`**: `PinF4`'s, at the
entry state `s0` of the same witness, carried along `VSteps4` (`VSteps4.genv_eq`). -/
theorem reach4_libTable {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) :
    Equiv.Whole.GlueF4.LibTable (Equiv.Corr.lower p) F x.st.2.2 := by
  obtain ⟨_, _, _, _, _, he, hvs, _, _, _, hP⟩ := hx
  rw [Equiv.Whole.GlueF4.VSteps4.genv_eq hvs |>.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)]
  exact hP.2.2.1

/-- **`RetResumeN5` holds for every program in the setting**. -/
theorem retResumeN5 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) (F : FTab) :
    Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F := by
  intro x c c' cs v s2 s3 s3' fm hx hc hxt hr hfm hsim h3 h3'
  obtain ⟨ws, hC⟩ := hs.2.2.1.1
  obtain ⟨y, i, code, dt, cc, fv, args, dfg, b0, hy, hyc, hcode, hi, hfrm, hprem, hfv, hdm, hname, hb0,
    hst, hS⟩ := frame_decomp hx hc
  have hside : ∀ x', FrameSteps (Equiv.Corr.lower p) F (c :: cs)
      (calleeEntry dfg b0 c cs c.st args y.log) x' → CallSide (Equiv.Corr.lower p) F x' :=
    fun x' h => callSide_reach4 hs hC (hy.steps (.step hst (frameSteps_toVSteps4 h)))
  have hinv : ∀ x', FrameSteps (Equiv.Corr.lower p) F (c :: cs)
      (calleeEntry dfg b0 c cs c.st args y.log) x' →
      Equiv.Whole.PrefixLockLocalsStep.isInvoke x'.top.term = false :=
    fun x' h => Equiv.Whole.PrefixLockNoInvoke.noInvoke_reach4 hs (hy.steps (.step hst (frameSteps_toVSteps4 h)))
  obtain ⟨hchk, hcc, hra, hpa, hfa, hlen, hph, -, -⟩ :=
    callSide_reach4 hs hC hy i code c.st dt cc fv args c.kV dfg hcode hi hprem hfv hdm hname
  have hspec : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) c.st (.inr v) (retSt c.st s2 fm) :=
    frame_callSpec hfv hchk hcc hra hpa hfa hlen hb0 (hph b0 hb0) hS hside hinv
      (reach4_libTable (hy.steps (.step hst (.refl _)))) hc hxt hr hfm
  refine callerSim_ret_runsTo_out hsim ?_ h3 h3'
  intro b pre i' dt' cc' fv' args' hfind hblk hpin
  rw [hfrm] at hfind hblk hpin
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    pinned_callData hs hy hcode hi hprem hfind hblk hpin
  exact hspec

/-- **Leg R with no premise left**: `PrefixLockRetLeg.leg_ret` at `retResumeN5`. -/
theorem leg_ret_of_setting : Equiv.Whole.PrefixLockL4.leg_ret_stmt :=
  Equiv.Whole.PrefixLockRetLeg.leg_ret (fun _ _ _ hs F => retResumeN5 hs F)

end Equiv.Whole.PrefixLockRetResume
