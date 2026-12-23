import LLVM2Lean.IR.Sound.EhExec

/-!
# Checker soundness, dynamic half (docs: reading a module, "The checker is sound")

The frame invariant of `Sound/Frame.lean`, kept by the three primitives of `sem cfg m`
(`FrameSteps`), is a `FrameInv` (`FVM/Core/Machine/Invariant.lean`), so the big step `Module.call`
and the machine from the empty stack keep it, and raise no `illFormed` outcome. The whole-program
run (module initialisation, the machine above the start frame) is `Sound/Run.lean`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

section
variable [Who]

/-- The primitives of `sem cfg m` keep the frame invariant, one statement per primitive. -/
structure FrameSteps (cfg : SemCfg) (m : Module) : Prop where
  init : ∀ g c, ST (Pre m g c) (IR.init cfg m c) (FrameOk m g c)
  fnStep : ∀ g c fr, ST (FrameOk m g c (.fn fr)) (fnStep cfg m fr) (StepOk m g c)
  envStep : ∀ g c e, ST (FrameOk m g c (.env e)) (envStep cfg m e) (StepOk m g c)
  fnResume : ∀ g c fr c' r, Susp m c (.fn fr) c' →
    ST (Post m (g + 1) c' r) (fnResume m fr r) (ResumeOk m g c)
  envResume : ∀ g c e c' r, Susp m c (.env e) c' →
    ST (Post m g c' r) (EnvFrame.resume e r) (ResumeOk m g c)

end

section
variable {w : Who}

/-- The step postcondition, from `StepOk`. -/
theorem stepPost_of_stepOk {m : Module} {g : Nat} {c : CallTarget} (x : StepRes) (o : Orc)
    (s : St) (h : List Event) (hx : StepOk m g c x s) :
    stepPost (fun fr (_ : Orc) s (_ : List Event) => FrameOk m g c fr s)
      (fun r (_ : Orc) s (_ : List Event) => Post m g c r s)
      (fun fr c' => ⌜Susp m c fr c'⌝ ⊓ fun (_ : Orc) s (_ : List Event) =>
        Pre m (calleeG g fr) c' s) x o s h := by
  match x, hx with
  | .inl _, hx => exact hx
  | .inr (.inl _), hx => exact hx
  | .inr (.inr (c', fr)), ⟨hs, hp⟩ =>
    simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
      ofProp_prop_eq]
    exact ⟨hs, hp⟩

end

section
variable [Who]

/-- **The frame invariant of checker soundness**, from its primitive steps. -/
def frameInv {cfg : SemCfg} {m : Module} (S : FrameSteps cfg m) :
    FrameInv DivOK Nat (sem cfg m) noIll where
  pre g c _ s _ := Pre m g c s
  post g c r _ s _ := Post m g c r s
  frame g c fr _ s _ := FrameOk m g c fr s
  susp _ c fr c' := Susp m c fr c'
  callee g _ fr _ := calleeG g fr
  init g c := S.init g c
  fstep g c fr := by
    match fr with
    | .fn fr => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (S.fnStep g c fr)
            (fun x o s h hx => stepPost_of_stepOk x o s h hx) o s hh hs⟩
    | .env e => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (S.envStep g c e)
            (fun x o s h hx => stepPost_of_stepOk x o s h hx) o s hh hs⟩
  resume g c fr c' r hs := by
    match fr with
    | .fn fr => exact ⟨fun o s hh h => Triple.entails_wp_of_post (S.fnResume g c fr c' r hs)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
    | .env e => exact ⟨fun o s hh h => Triple.entails_wp_of_post (S.envResume g c e c' r hs)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
  divPre _ _ := divOK_noIll _
  divFrame _ _ _ := divOK_noIll _

end

section
variable {w : Who}

/-- **No `illFormed` outcome, from the primitive steps**: a call started at ghost depth `g`
from a state satisfying the invariant, with arguments that fit its callee, ends (if it ends) in
the invariant at depth `g` with a result that fits the call, and never raises `illFormed`; at
every oracle. -/
theorem call_of_steps {cfg : SemCfg} {m : Module} (S : FrameSteps cfg m) (g : Nat)
    (c : CallTarget) : ST (Pre m g c) (Module.call cfg m c) (Post m g c) :=
  (frameInv S).callBig g c

/-- The primitive steps of a checked module, from the per-definition lemmas and the two leaves
still assumed. -/
theorem frameSteps {cfg : SemCfg} {m : Module} (hm : m.wf = .ok ())
    (hL : LibcExecOk cfg m) (hA : EnvActOk cfg m) : FrameSteps cfg m where
  init := ST.init hm
  fnStep := ST.fnStep hm constOk (intrinsicOk cfg) (instOk constOk) ehOk
  envStep := envStepOk hm hL ehExecOk hA
  fnResume := ST.fnResume hm constOk ehOk
  envResume := ST.envResume

/-- **Checker soundness, dynamic half** (docs: reading a module, "The checker is sound"). A call of
a module the checker accepts, started at memory-frame depth `g` from a state whose address table,
active functions and exit handlers fit the module (`Inv m g`), with arguments that fit the callee
(`CallTarget.ArgsOk`), never raises an `illFormed` outcome, at every oracle; if it returns, it is at
depth `g` again with a result of the callee's return type.

Assumed, each a named hypothesis: the two per-definition lemmas of the environment not proved yet
(`LibcExecOk`: the built-in library functions; `EnvActOk`: the frame step of an unknown external
function, `EnvFrame.step`; docs: reading a module, "The checker is sound"; limits, "The trusted
base"). -/
theorem Module.call_noIll {cfg : SemCfg} {m : Module} (hm : m.wf = .ok ())
    (hL : LibcExecOk cfg m) (hA : EnvActOk cfg m) (g : Nat) (c : CallTarget) :
    ST (Pre m g c) (Module.call cfg m c) (Post m g c) :=
  call_of_steps (frameSteps hm hL hA) g c

end

section
variable [Who]

/-- The `illFormed` outcomes. -/
def IsIllFormed (e : Outcome) : Prop := ∃ w, e = .illFormed w

end

section
variable {w : Who}

/-- **No run of a call of a checked module ends in `illFormed`** (docs: reading a module, "The
checker is sound"), at every oracle: a call of the defined function `f` with arguments of its
parameter types, from any state whose address table, active functions and exit handlers fit the
module (`St.Ok`), on the big step `Module.call` and on the explicit-stack machine. Same assumptions
as `Module.call_noIll`. -/
theorem Module.call_not_illFormed {cfg : SemCfg} {m : Module} (hm : m.wf = .ok ())
    (hL : LibcExecOk cfg m) (hA : EnvActOk cfg m) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {args : List Val} (hargs : Val.haveTys args fn.ty.params = true)
    (argTys : List Ty) (site : FnAttrs) (o : Orc) {s : St} (hs : St.Ok m s) :
    (∀ l e s', (Module.call cfg m ⟨.fn f, args, argTys, site⟩).run o s = .ret l (.error e, s') →
      ¬ IsIllFormed e) ∧
    (∀ l e s', (runM (sem cfg m) (.call ⟨.fn f, args, argTys, site⟩ [])).run o s =
      .ret l (.error e, s') → ¬ IsIllFormed e) := by
  have hl := Typing.haveTys_length hargs
  have hpre : Pre m s.mem.frames.length ⟨.fn f, args, argTys, site⟩ s :=
    ⟨⟨hs, rfl⟩, fn, hf, by rw [← hl, List.take_length]; exact hargs, Or.inr hl⟩
  have key := (Module.call_noIll hm hL hA s.mem.frames.length
    ⟨.fn f, args, argTys, site⟩).run (o := o) hpre
  have hne : ∀ e, NotIll e → ¬ IsIllFormed e := fun e h ⟨w, hw⟩ => by subst hw; exact h
  refine ⟨fun l e s' hrun => ?_, fun l e s' hrun => ?_⟩
  · rw [hrun] at key; exact hne e key
  · rw [runM_call_nil] at hrun
    rw [show Module.call cfg m = callBig (sem cfg m) from rfl, hrun] at key
    exact hne e key

end

end LLVM2Lean.IR.Sound
