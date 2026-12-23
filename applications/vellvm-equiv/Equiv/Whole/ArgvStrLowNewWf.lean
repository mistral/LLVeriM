import Equiv.Whole.ArgvStrLowStart
import Equiv.Whole.ArgvStrAvoidResumeShape
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.UBFreeOracleIndepAAux

/-!
# `Mem.Wf` along the `"todo"` run

`wf_reach6 : OnReach fun _ _ _ _ x => x.2.mem.Wf`: in the setting `StrCtx`, every `ReachL`
configuration of the `"todo"` run (`argcArgsL "todo"` at `oracleOf6`) has a well-formed memory.
The premise's `NewLowRestStmt` arms take (`hW : x.2.mem.Wf`).

**Route**: the induction of `UBFreeOracleIndepAAux.wf_of_reach`, with its two premises discharged
in the setting:
* **start** (`wf_start6`): `mainSetupG` splits into `initModule`'s run (`aak_initModule`, whose
  invariant includes `Mem.Wf`) and `argcArgsL "todo"`'s, which is `argvSetupL`'s
  (`argcArgsL_run`, `kt_argvSetupL_wf`).
* **a function frame's resumption** runs as its layer view (`fnResume_eq_layer`) when no call-site
  argument of the frame is `byval` (`CopiesOK`, `copiesOK_of_noByval`): every suspended function
  frame of a reached configuration is `FrameF4` (`stackF4_of_reach` from `strShape_reach`), whose
  fifth conjunct gives plain argument attributes.
* the other arms: `viewK_init`, `wfK_fnStep`, `wfK_envStep`, `wfK_envResume`; an empty stack does
  not resume.

Nothing is assumed. Rule 6 is in `ArgvStrLowNewWfExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.UBFreeOracleIndepAAux (copiesOK_of_noByval)

/-- **The set-up of the `"todo"` run ends in a well-formed memory.** -/
theorem wf_start6 {m : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) : s.mem.Wf := by
  letI : Who := Who.main
  obtain ⟨l1, s1, h1, l2, vs, h2⟩ := mainSetupG_split_args h
  have hw1 : s1.mem.Wf := by
    have := (@aak_initModule Who.main m).run (o := o) (s := St.init) ⟨Mem.Wf.empty, aliveAll_empty⟩
    rw [h1] at this
    exact this.1
  obtain ⟨l', v, h3⟩ := argcArgsL_run h2
  have := (Equiv.Sim.NoFrag4MemExamples.kt_argvSetupL_wf "todo").run (o := o) (s := s1) hw1
  rw [h3] at this
  exact this

/-- **`Mem.Wf` at every `ReachL` configuration of the `"todo"` run.** -/
theorem wf_reach6 : OnReach fun _ _ _ _ x => x.2.mem.Wf := by
  intro p m f fn l s1 hS x hx
  have hSh := shapeCtx_of_strShape strShape_reach hS
  letI : Who := Who.main
  induction hx with
  | start h => exact wf_start6 h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    have hst := stackF4_of_reach hSh hx
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih hst ⊢
    match c, hx, ih, h, hst with
    | .call cc st, hx, ih, h, _ =>
      obtain ⟨fr, h1, -⟩ := run_map_ok h
      change (init {} m cc : M CallFrame).run _ s = _ at h1
      have := ((viewK_init (w := Who.main) {} m cc).wfK).run (o := oracleOf6 p m "todo") (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.fn fr) st, hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (fnStep {} m fr : M StepRes).run _ s = _ at h1
      have := (wfK_fnStep (w := Who.main) {} m fr).run (o := oracleOf6 p m "todo") (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.env e) st, hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (envStep {} m e : M StepRes).run _ s = _ at h1
      have := (wfK_envStep (w := Who.main) {} m e).run (o := oracleOf6 p m "todo") (s := s) ih
      rw [h1] at this
      exact this
    | .ret r [], hx, ih, h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h, hst =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (fnResume m fr r : M (CallFrame ⊕ Ret)).run _ s = _ at h1
      have hF : Equiv.Whole.UBFreeOracleIndepB.FrameF4 fr := hst (.fn fr) List.mem_cons_self
      have hA := hF.2.2.2.2.1
      rw [fnResume_eq_layer (w := Who.main) m fr r _ s
        (copiesOK_of_noByval (fun a ha => by rw [hA a ha]) _ _)] at h1
      have := (wfK_fnResumeL (w := Who.main) m fr r).run (o := oracleOf6 p m "todo") (s := s) ih
      rw [h1] at this
      exact this
    | .ret r (.env e :: st), hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (EnvFrame.resume e r : M (CallFrame ⊕ Ret)).run _ s = _ at h1
      have := (wfK_envResume e r).run (o := oracleOf6 p m "todo") (s := s) ih
      rw [h1] at this
      exact this

end Equiv.Whole.ArgvStrEq
