import Equiv.Whole.StartLinkActPlainNFKit
import Equiv.Whole.StartLinkAccessFreeL

/-!
# `StartActPlain_stmt`: the named pieces of the `nofree` walk

`StartLinkStepEnvKit.StartActPlain_stmt` asks, at every
reached configuration of the linked run, that the last activation (the start function's) is plain
and not `nofree`. The plain half is `PF` along `ReachL` (`PlainActsWalk.reachL_arms` with
`pfArms_lm`). The `nofree` half (`StartLinkActPlain`) is an induction on `ReachL` over the flags
`NF s = s.acts.map (·.nofree)` (`StartLinkActPlainNF.NF`), with an internal depth invariant
(at least one activation per function frame; a pending call over no function frame is the start
call). It reads one named piece per transition, each proved in its own file:

* `SetupNF_stmt` (`StartLinkActPlainStart`): the set-up ends with no activation and no
  exit handler, and returns the start call.
* `StartFnNF_stmt`: the start function is not `nofree`.
* `InitNF_stmt`: `init` pushes the callee's flag for a definition, nothing for a
  declaration (whose frame is not an exit frame).
* `StartLinkActPlainNF.nf_fnStep_lm`: a function step drops the head flag on a
  return and keeps the flags otherwise.
* `EnvNF_stmt`: an environment step at `lm` keeps no exit handler, only
  prepends flags (keeps them in exit processing, where it returns), and never returns a function
  frame or a call.
* `FnResumeNF_stmt`, `EnvResumeNF_stmt`: a resumption with a result keeps the flags.

None of these is a premise of `StartActPlain_stmt`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActPlain
set_option autoImplicit false

open Equiv.Whole.StartLinkActPlainNF (NF NFStep)

/-- **(a) The set-up**: the linked set-up ends with no activation and no exit handler, and returns
the start call with no call-site attributes. -/
def SetupNF_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module), Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m →
    Start.link m = .ok lm →
  ∀ (o : Orc) (l : List Event) (c : CallTarget) (s : St),
    (mainSetupG lm (Start.startFn lm) (pure [])).run o St.init = .ret l (.ok c, s) →
    s.acts = [] ∧ s.atexit.handlers = [] ∧ c.code = .fn (Start.startFn lm) ∧ c.site = {}

/-- **(b) The start function** is not `nofree` (met with no call-site attributes). -/
def StartFnNF_stmt : Prop :=
  ∀ (m lm : Module), Start.link m = .ok lm →
  ∀ fn : Func, lm.funcs[Start.startFn lm]? = some fn → (fn.attrs.meet {}).nofree = false

/-- **(c) A call starts**: a definition's frame pushes its activation's flag; a declaration's
environment frame (whose callee is not a definition) pushes none and is not an exit frame. -/
def InitNF_stmt : Prop :=
  ∀ (m : Module) (c : CallTarget) (o : Orc) (s : St) (l : List Event) (fr : CallFrame) (s' : St),
    (letI : Who := Who.main; (IR.init (H := Mem) {} m c : M CallFrame)).run o s =
      .ret l (.ok fr, s') →
    (∀ ff, fr = .fn ff → ∃ f fn, c.code = .fn f ∧ m.funcs[f]? = some fn ∧
      NF s' = (fn.attrs.meet c.site).nofree :: NF s) ∧
    (∀ e, fr = .env e → (∀ f, c.code ≠ .fn f) ∧ e.exit = none ∧ NF s' = NF s)

/-- **(d) An environment step at the linked module**: from no exit handler, under `PF` and the
default `memory(...)`, it keeps no exit handler and only prepends flags; in exit processing it
keeps them and returns; it never returns a function frame and never calls. -/
def EnvNF_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module), Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m →
    Start.link m = .ok lm →
  ∀ (e : EnvFrame) (o : Orc) (s : St) (l : List Event) (y : StepRes) (s' : St),
    s.atexit.handlers = [] → Equiv.Ops.PF s = true → e.attrs.mem = {} →
    (letI : Who := Who.main; (IR.envStep (H := Mem) {} lm e : M StepRes)).run o s =
      .ret l (.ok y, s') →
    s'.atexit.handlers = [] ∧ (∃ pre, NF s' = pre ++ NF s) ∧
    (e.exit ≠ none → NF s' = NF s ∧ ∃ r, y = .inr (.inl r)) ∧
    (∀ fr, y ≠ .inl (.fn fr)) ∧ (∀ c f, y ≠ .inr (.inr (c, f)))

/-- **(e) A function frame takes a result** (`k = .inst`, as every suspended frame of the run):
the flags are kept. -/
def FnResumeNF_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module), Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m →
    Start.link m = .ok lm →
  ∀ (fr : FnFrame) (v : Val) (o : Orc) (s : St) (l : List Event) (y : CallFrame ⊕ Ret) (s' : St),
    fr.k = .inst → Equiv.Ops.PF s = true →
    (letI : Who := Who.main; (IR.fnResume (H := Mem) lm fr (.ret v) : M (CallFrame ⊕ Ret))).run o s =
      .ret l (.ok y, s') →
    NF s' = NF s

/-- **(f) An environment frame takes a result**: the flags are kept. -/
def EnvResumeNF_stmt : Prop :=
  ∀ (e : EnvFrame) (v : Val) (o : Orc) (s : St) (l : List Event) (y : CallFrame ⊕ Ret) (s' : St),
    (letI : Who := Who.main; (EnvFrame.resume (H := Mem) e (.ret v) : M (CallFrame ⊕ Ret))).run o s =
      .ret l (.ok y, s') →
    NF s' = NF s

end Equiv.Whole.StartLinkActPlain
