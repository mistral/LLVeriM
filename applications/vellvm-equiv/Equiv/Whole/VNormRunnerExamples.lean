import Equiv.Whole.VNormRunner
import Equiv.Whole.ExamplesRunF1Recurse

/-!
# Rule 6 for `VNormRunner`

The program is `recurse.ll` (`stage0/fidelity`): `@main` calls `@f(i32 1000)`, and `@f` calls itself
on `%m = n - 1`. Two call sites, both real F4 call instructions (`instrOkD4`).

* **Instance** (`main_call_pinned`, `f_call_pinned`): at each call site, every `CallPrem` (the premise
  of a `VStep.call`, ghost or not) from the instruction's tree and state has the real call data and
  call-time state: callee `fv` (the binding of `@f`), arguments `[(i32, 1000)]` resp. `[(i32, n)]`
  read from the real locals, and `s1 = s`. Proof: the real `CallPrem` (`Call.VRun_call_to_event`,
  any runner), `nwalkOneCall_call_instr` and `vstep_call_real`.
* **Mutation: the weight is necessary** (`weight_necessary`). With the call weight fixed at `0`,
  `NRunner` alone admits a ghost: on `recurse.ll`'s function table, the tree `Ret ()` in the entry state
  `TauTo`-reaches the run of a call node `@f(i32 0)` in that state (the call returns, both runs end in
  `Ret none`), but no call node is on `Ret ()`'s walk. So `ghost_on_walk`'s conclusion fails for the
  single runner `NRunner _ 0`; its proof needs the weight `A + 1` on the ghost's call.

Standard axioms only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.ExamplesRunF1 Equiv.Whole.ExamplesRunF1Recurse
open Equiv.Whole.VNormRunner
open Equiv.Whole.RunHypF3 (FTab)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Equiv.Whole.VNormRunnerExamples

/-- `@main`'s call `%r = call i32 @f(i32 1000)` (`mfacts`: the first instruction of `@main`). -/
def mainCall : instr_id × instr dtyp :=
  (IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f"))))
    [((i32, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] [])

/-- `@f`'s call `%r = call i32 @f(i32 %m)` (`bs_facts`: the second instruction of block `%s`). -/
def fCall : instr_id × instr dtyp :=
  (IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f"))))
    [((i32, EXP_Ident (ID_Local (Name (string% "m")))), [])] [] [])

theorem mainCall_in : ∃ md rest, blk_code mb0 = (mainCall, md) :: rest := by
  obtain ⟨-, -, -, md1, md2, -, -, hc, -⟩ := mfacts
  exact ⟨md1, _, hc⟩

theorem fCall_in : ∃ c1 md rest, blk_code bs = c1 :: (fCall, md) :: rest := by
  obtain ⟨-, -, md1, md2, md3, -, -, hc, -⟩ := bs_facts
  exact ⟨_, md2, _, hc⟩

theorem ok_main : Equiv.Corr.instrOkD4 false [Name (string% "f")] [] [] false mainCall = true := by
  decide +kernel
theorem ok_f : Equiv.Corr.instrOkD4 false [Name (string% "f")] [] [] false fCall = true := by
  decide +kernel

/-- The real `CallPrem` of a call instruction of `@f` (`Call.VRun_call_to_event`). -/
theorem real_prem (F : FTab) (args : List ((dtyp × exp dtyp) × List param_attr))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS)
    (dvs : List dvalue) (fv : dvalue) (hpa : args.all (fun p => p.2.isEmpty) = true)
    (hdvs : args.mapM (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name (string% "f")) (globals s) = some fv) :
    CallPrem F (denote_instr ((IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global
        (Name (string% "f")))) args [] []), md) va) s i32 CC_Ccc fv (Call.callArgs args dvs)
      (Call.callPost (IId (Name (string% "r"))) i32 [] md) s := by
  intro T O r _ k
  exact Call.VRun_call_to_event r _ i32 (string% "f") args [] md va hint_f hpa rfl k s dvs fv hdvs hfv

/-- **Instance, `@main`'s call**: every call premise at `@main`'s call instruction (a ghost
`VStep.call`'s included) has the real callee, the real argument `i32 1000` and the real state. -/
theorem main_call_pinned (F : FTab) (md : List (metadata dtyp))
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) (fv : dvalue)
    (hfv : Maps.lookup (Name (string% "f")) (globals s) = some fv)
    {dt : dtyp} {cc : cconv} {fv' : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (hg : CallPrem F (denote_instr (mainCall, md) va) s dt cc fv' args K s1) :
    dt = i32 ∧ cc = CC_Ccc ∧ fv' = fv ∧ args = [(i32, vi (BitVec.ofNat _ 1000))] ∧ s1 = s := by
  exact vstep_call_real hg (real_prem F [((i32, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])]
    md va s [vi (BitVec.ofNat _ 1000)] fv rfl
    (by simp only [List.mapM_cons, List.mapM_nil, lit1000]; rfl) hfv) (nwalkOneCall_call_instr F ok_main md va s)

/-- **Instance, `@f`'s recursive call**: every call premise at `@f`'s call instruction has the real
callee, the real argument (the value of `%m` in the real locals) and the real state. -/
theorem f_call_pinned (F : FTab) (md : List (metadata dtyp))
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) (fv v : dvalue)
    (hfv : Maps.lookup (Name (string% "f")) (globals s) = some fv)
    (hm : Maps.lookup (Name (string% "m")) (locals s) = some v)
    {dt : dtyp} {cc : cconv} {fv' : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (hg : CallPrem F (denote_instr (fCall, md) va) s dt cc fv' args K s1) :
    dt = i32 ∧ cc = CC_Ccc ∧ fv' = fv ∧ args = [(i32, v)] ∧ s1 = s := by
  exact vstep_call_real hg (real_prem F [((i32, EXP_Ident (ID_Local (Name (string% "m")))), [])] md va s [v] fv rfl
    (by simp only [List.mapM_cons, List.mapM_nil, atomVal, hm]; rfl) hfv) (nwalkOneCall_call_instr F ok_f md va s)

/-- **Mutation: the weight is necessary.** On `recurse.ll`'s function table `F` and entry state `s0`,
with call weight `0`, the run of `Ret ()` from `s0` `TauTo`-reaches the run of the call node
`@f(i32 0)` in `s0` (the call returns `0`; both runs are `Ret none`), its walk is finite, and no call
node is on it. So `ghost_on_walk`'s premise at the single weight `0` does not give its conclusion.
The source tree `Ret ()` is synthetic, not an instruction's tree: `ghost_on_walk` is generic in the
tree, so one tree for which the weight-`0` premise holds and the conclusion fails shows the
quantification over weights is needed. -/
theorem weight_necessary : ∃ (F : FTab) (s0 : FusedS) (fv : dvalue),
    WFin (nx (mcfg_ctx F)) ((Ret () : CFGtop Unit), s0) ∧
    TauTo (nrun (mcfg_ctx F) (fun _ _ => 0) (Ret () : CFGtop Unit) s0)
      (nrun (mcfg_ctx F) (fun _ _ => 0)
        (Vis (.inl1 (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ 0))])) (fun _ => (Ret () : CFGtop Unit))) s0) ∧
    ¬ ∃ q, Reach (nx (mcfg_ctx F)) ((Ret () : CFGtop Unit), s0) q ∧
      callData q.1 = some (i32, CC_Ccc, fv, [(i32, vi (BitVec.ofNat _ 0))]) := by
  obtain ⟨F, fv, a, s0, -, -, -, -, -, -, hnull, htab⟩ :=
    Equiv.Sim.VMainF1.interpreter_main_entry_F1 (link_all [recurseP] []) recurseV [fDf, mDf] mDf lower_recurse
      rfl rfl rdefs (by decide +kernel)
      (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨fvf, hlf, hdf⟩ := htab fDf (by simp)
  obtain ⟨s2, fr, hcs, -⟩ := call_f F fvf hdf (chk_of hnull hdf) 0 (by decide) s0 hlf
  have hstop : nstep0 (mcfg_ctx F) ((Ret () : CFGtop Unit), s0) = none := nstep0_ret _ _ _
  have hnx : nx (mcfg_ctx F) ((Ret () : CFGtop Unit), s0) = none := by simp [nx, hstop]
  refine ⟨F, s0, fvf, .stop hnx, ?_, ?_⟩
  · have hex : ∃ p : (exc ⊕ dvalue) × FusedS,
        CallSpec (mcfg_ctx F) (Call i32 CC_Ccc fvf [(i32, vi (BitVec.ofNat _ 0))]) s0 p.1 p.2 :=
      ⟨(.inr (vi (BitVec.ofNat _ 0)), retSt s0 s2 fr), hcs⟩
    have hst : nstep0 (mcfg_ctx F) (Vis (.inl1 (Call i32 CC_Ccc fvf [(i32, vi (BitVec.ofNat _ 0))]))
        (fun _ => (Ret () : CFGtop Unit)), s0) = some (0, ((Ret () : CFGtop Unit), (Classical.choose hex).2)) := by
      rw [nstep0_vis]; simp only [evStep, hex, ↓reduceDIte]
    have e : nrun (mcfg_ctx F) (fun _ _ => 0)
        (Vis (.inl1 (Call i32 CC_Ccc fvf [(i32, vi (BitVec.ofNat _ 0))])) (fun _ => (Ret () : CFGtop Unit))) s0 =
        Ret none := by
      unfold nrun
      rw [runW_step (nx _) (wt _ _) term (p' := ((Ret () : CFGtop Unit), (Classical.choose hex).2)) (by simp [nx, hst])]
      rw [runW_stuck (nx _) (wt _ _) term (by simp [nx, nstep0_ret])]
      simp only [wt, hst, term, observe_Ret]
      split <;> rfl
    rw [e, nrun_stuck _ _ hstop]
    exact .refl _
  · rintro ⟨q, hq, hc⟩
    cases hq with
    | refl => simp [callData_ret] at hc
    | step h _ => rw [hnx] at h; cases h

end Equiv.Whole.VNormRunnerExamples
