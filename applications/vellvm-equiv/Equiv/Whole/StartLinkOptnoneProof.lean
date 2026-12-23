import Equiv.Whole.StartLinkOptnoneStep
import Equiv.Whole.StartLinkNoStampRest

/-! # startlink: the assembly of `allOptnone_step4_stmt`

`allOptnone_step4_stmt` (`StartLinkOptnone`) from its pieces, by the state-map kit (`StateMapComm`)
at `W := withOpt b`. At a reached configuration `(c, s)`, the machine step is the step primitive of
`c` (`stepM`): `init` at a call, `fnStep`/`envStep` at a running frame, `fnResume`/`EnvFrame.resume`
at a return into a suspended frame, `pure` at the last return. When that primitive commutes with
`withOpt b` from `s` (`CommAt (withOpt b) o (· = s)`), so does the machine step (`machineT_comm`),
and `mapCfg (withOpt b)` is `withOptR b` (`mapCfg_withOpt`).

**The pieces** (each a named `Prop` here; the assembly `allOptnone_step4_of_arms` has no `sorry`):

* `noStamp_reach4` (`StartLinkNoStampProof`; not a premise): no stamp at a
  reached configuration. The assembly reads it to give each arm `NoStamp` (`Reached4`) and, at an
  environment frame, its stamp-free arguments.
* `allOptnone_envStep_stmt` (`StartLinkOptnoneStep`): the
  environment step of a built-in that is not in exit processing. Its `DeclsBuiltin m` premise comes
  from `CorrP` (`declsBuiltin_of_corr`), its stamp-free arguments from `NoStamp`.
* the arms, each at a reached configuration of its shape (`Reached4`: `InF4`, `CorrP`, `startL`,
  `ReachL` and `NoStamp`), stating that the primitive commutes with `withOpt b` from that state:
  `CallArm` (`init`), `FnStepArm` (`fnStep`), `EnvExitArm` (`envStep` of a frame in exit processing,
  `exitStep`), `FnResumeArm` (`fnResume`), `EnvResumeArm` (`EnvFrame.resume`).

The arms are proof obligations, not premises of any statement: `allOptnone_step4_stmt` is unchanged.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

/-- **A reached F4 configuration**: `x` is reached by `runL m f args`'s machine at oracle `o`
(`ReachL`, from `startL m file`) for an F4 program `p` with counterpart `m`, and holds no stamp
(`NoStamp`, which `noStamp_reach4` gives at every such `x`). The arms are stated at such
configurations. -/
def Reached4 (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId)
    (args : M (List Val)) (o : Orc) (x : MCfg) : Prop :=
  Equiv.Fragment.InF4 p ∧ Equiv.Corr.CorrP p m ∧ Equiv.Whole.startL m file = some (f, args) ∧
    ReachL m f args o x ∧ NoStamp x

/-- **(c4) arm `init`**: at a reached call configuration, the callee's set-up commutes with
`withOpt b` from the state. -/
def CallArm : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (c : CallTarget) (st : List CallFrame) (s : St) (b : Bool),
    Reached4 p m file f args o (.call c st, s) →
      CommAt (withOpt b) o (fun t => t = s) (haveI : Who := Who.main; init {} m c : M CallFrame)

/-- **(c4) arm `fnStep`**: at a reached configuration running a function frame, its step commutes
with `withOpt b` from the state. -/
def FnStepArm : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (fr : FnFrame) (st : List CallFrame) (s : St) (b : Bool),
    Reached4 p m file f args o (.exec (.fn fr) st, s) →
      CommAt (withOpt b) o (fun t => t = s) (haveI : Who := Who.main; fnStep {} m fr : M StepRes)

/-- **(c4) arm exit processing**: at a reached configuration running an environment frame in exit
processing (`e.exit = some _`, `exitStep`), its step commutes with `withOpt b` from the state. -/
def EnvExitArm : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St) (b : Bool),
    Reached4 p m file f args o (.exec (.env e) st, s) → e.exit.isSome →
      CommAt (withOpt b) o (fun t => t = s) (haveI : Who := Who.main; envStep {} m e : M StepRes)

/-- **(c4) arm `fnResume`**: at a reached return into a suspended function frame, the resumption
commutes with `withOpt b` from the state. -/
def FnResumeArm : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (r : Ret) (fr : FnFrame) (st : List CallFrame) (s : St) (b : Bool),
    Reached4 p m file f args o (.ret r (.fn fr :: st), s) →
      CommAt (withOpt b) o (fun t => t = s)
        (haveI : Who := Who.main; fnResume m fr r : M (CallFrame ⊕ Ret))

/-- **(c4) arm `EnvFrame.resume`**: at a reached return into a suspended environment frame, the
resumption commutes with `withOpt b` from the state. -/
def EnvResumeArm : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (r : Ret) (e : EnvFrame) (st : List CallFrame) (s : St) (b : Bool),
    Reached4 p m file f args o (.ret r (.env e :: st), s) →
      CommAt (withOpt b) o (fun t => t = s) (EnvFrame.resume e r : M (CallFrame ⊕ Ret))

/-- The kit's map on a step's result is `withOptR`. -/
theorem mapCfg_withOpt (b : Bool) : mapCfg (withOpt b) = withOptR b := by
  funext y
  rcases y with ⟨c, s⟩ | ⟨r, s⟩ <;> rfl

/-- An environment frame's arguments are among a configuration's values (`cfgVals`). -/
theorem envArgs_noStamp {e : EnvFrame} {st : List CallFrame} {s : St}
    (h : NoStamp (.exec (.env e) st, s)) : ∀ v ∈ e.args, Val.noStamp v = true :=
  fun v hv => h.1 v (List.mem_append_left _ hv)

/-- **The primitive at a reached configuration commutes**, from the arms and c4 step 3. -/
theorem stepM_comm_of_arms (h3 : allOptnone_envStep_stmt) (hC : CallArm) (hF : FnStepArm)
    (hX : EnvExitArm) (hRF : FnResumeArm) (hRE : EnvResumeArm)
    {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} {c : FVM.MState CallTarget CallFrame Ret} {s : St} (b : Bool)
    (hx : Reached4 p m file f args o (c, s)) :
    CommAt (withOpt b) o (fun t => t = s) (stepM m c) := by
  match c, hx with
  | .call ct st, hx => exact CommAt.stepM_call (hC p m file f args o ct st s b hx)
  | .exec (.fn fr) st, hx => exact CommAt.stepM_fn (hF p m file f args o fr st s b hx)
  | .exec (.env e) st, hx =>
    apply CommAt.stepM_env
    cases he : e.exit with
    | some how => exact hX p m file f args o e st s b hx (by rw [he]; rfl)
    | none =>
      have hdb : Equiv.Corr.DeclsBuiltin m :=
        Equiv.Corr.declsBuiltin_of_corr hx.2.1.1 (Equiv.Corr.lower_F4 p hx.1)
      exact (h3 m e b hdb he (envArgs_noStamp hx.2.2.2.2) o).mono fun _ _ => trivial
  | .ret r [], _ => exact CommAt.stepM_ret_nil
  | .ret r (.fn fr :: st), hx => exact CommAt.stepM_resume_fn (hRF p m file f args o r fr st s b hx)
  | .ret r (.env e :: st), hx =>
    exact CommAt.stepM_resume_env (hRE p m file f args o r e st s b hx)

/-- **(c4) from its pieces**: `allOptnone_step4_stmt` from c4 step 3 (`allOptnone_envStep_stmt`) and
the five arms, with the no-stamp invariant (`noStamp_reach4`). -/
theorem allOptnone_step4_of_arms (h3 : allOptnone_envStep_stmt) (hC : CallArm) (hF : FnStepArm)
    (hX : EnvExitArm) (hRF : FnResumeArm) (hRE : EnvResumeArm) : allOptnone_step4_stmt := by
  intro p m file f args hp hc hst o x b hR
  obtain ⟨c, s⟩ := x
  have hx : Reached4 p m file f args o (c, s) :=
    ⟨hp, hc, hst, hR,
      Equiv.Whole.StartLinkNoStampProof.noStamp_reach4 p m file f args hp hc hst o (c, s) hR⟩
  have h := machineT_comm (stepM_comm_of_arms h3 hC hF hX hRF hRE b hx) (rfl : s = s)
  rw [mapCfg_withOpt] at h
  exact h

end Equiv.Whole.StartLinkOptnone
