import SvComp.EnvKeeps
import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Spec.Call
import LLVM2Lean.IR.Progress.Rule2

/-!
# The big-step face of the SV-COMP properties

`UnreachCall`, `ValidMemSafety` and `NoOverflow` (`SvComp/Adapter.lean`) quantify over every
finite prefix of the adapter's machine. The program logic of `LLVM2Lean` (`fnBody`, `runBM`, the
walks over owned memory, contracts) works on the big-step call `callBig`. This module connects the
two, so that a task is proved as a triple on the big-step call of `main`, like the whole-program
proofs of LLVM2Lean's benchmark library `BenchProofs` (`llvm2lean/LLVM2Lean/Tests/Bench/`).

* **Machine prefixes from one run** (`good_of_prefix`): a step that ends a run with a bad outcome
  (`Outcome.isBad`) makes the run itself end with it, because at a fixed oracle the machine is
  deterministic. So a run that never ends with a bad outcome has only good steps along every
  prefix (`GoodStep`). Entering the monitored target raises `unsupported entryFailure`, and under
  no-overflow an overflowing signed operation raises `unsupported overflowFailure`; both are bad,
  so the same argument rules out reaching either.
* **The run is the big-step call, then the start frame** (`runM_call_cons`): the start frame
  returns the entry function's result once exit processing finds no handler. The admitted
  fragment has no `__cxa_atexit`, so no handler is ever registered (`noHandlersInv`).
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## Machine runs and their prefixes -/

section Prefixes

variable (step : MCfg → T Event (MCfg ⊕ MEnd))

/-- A run that never ends with a bad outcome: it ends with a result, with an outcome that is not
`Outcome.isBad`, or diverges. -/
def RunGood : T Event MEnd → Prop
  | .ret _ (.error e, _) => e.isBad = false
  | _ => True

/-- The configuration step continues its run: one step, then the rest of the run. -/
theorem iter_step_ret {x y : MCfg} {es : List Event} (h : step x = .ret es (.inl y)) :
    iter step x = T.prepend es (iter step y) := by
  rw [iter_unfold, h, T.ret_bind, kont_inl]

theorem runGood_prepend {es : List Event} {t : T Event MEnd} :
    RunGood (T.prepend es t) ↔ RunGood t := by
  cases t with
  | ret l r => obtain ⟨r, s⟩ := r; cases r <;> rfl
  | div s => rfl

/-- **Every prefix of a good run is followed by a good run.** -/
theorem runGood_of_prefix {x y : MCfg} {t : List Event}
    (hp : TStep.Star (toTStep step) x t y) (h : RunGood (iter step x)) :
    RunGood (iter step y) :=
  hp.inv (Inv := fun z => RunGood (iter step z)) (fun z z' es hz hst => by
    simp only [toTStep] at hst
    cases hm : step z with
    | ret l r =>
      rw [hm] at hst; simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      rw [iter_step_ret step hm, runGood_prepend] at hz
      exact hz
    | div _ =>
      rw [hm] at hst; simp only [Prod.mk.injEq, Sum.inl.injEq] at hst
      exact hst.2 ▸ hz) h

/-- A configuration step that terminates, from a configuration whose run is good, is a good step:
an outcome it ends with is the run's. -/
theorem goodEnd_of_runGood {x : MCfg} (h : RunGood (iter step x)) {es : List Event}
    {r : MCfg ⊕ MEnd} (hs : step x = .ret es r) : ∀ e s, r = .inr (.error e, s) → e.isBad = false := by
  rintro e s rfl
  rw [iter_unfold, hs, T.ret_bind, kont_inr] at h
  exact h

end Prefixes

/-! ## The adapter's machine terminates step by step -/

/-- `__VERIFIER_nondet_memory`'s step terminates and raises no `stackOverflow`: one answer per
byte, then one write of data bytes. -/
theorem noDivSO_nondetMemoryStep {P : Prop} {o : Orc} (e : EnvFrame) :
    NoDivSO P (nondetMemoryStep e) o := by
  unfold nondetMemoryStep; nodivso
  all_goals exact fun _ _ => SemM.exNoThrow_ok _

theorem noDivSO_memcmpStep (e : EnvFrame) {P : Prop} {o : Orc} :
    NoDivSO P (memcmpStep e) o := by
  unfold memcmpStep; nodivso

/-- **Design §6 rule 2 for the adapter**: its primitives are those of `IR.sem`, the monitor's
`unsupported`, the nondet steps, `__VERIFIER_nondet_memory`, and `memcmp`. -/
theorem sem_total (cfg : Config) (m : Module) : (sem cfg m).PrimsNoDivAll where
  init c o := by
    have h : NoDivSO (semCfg.budget = none) ((sem cfg m).init c) o := by
      simp only [sem]; nodivso
      all_goals exact noDivSO_init semCfg m c
    exact h.1
  fstep fr o := by
    match fr with
    | .fn fr =>
      have h : NoDivSO (semCfg.budget = none) ((sem cfg m).fstep (.fn fr)) o := by
        show NoDivSO _ (if cfg.property == .noOverflow then fnStepOv semCfg m fr
          else fnStep semCfg m fr) o
        split
        · unfold fnStepOv ovGuard; nodivso
          all_goals exact noDivSO_fnStep semCfg m fr
        · exact noDivSO_fnStep semCfg m fr
      exact h.1
    | .env e =>
      have h : NoDivSO (semCfg.budget = none) ((sem cfg m).fstep (.env e)) o := by
        simp only [sem]; nodivso
        all_goals first
          | exact noDivSO_envStep semCfg m e
          | exact noDivSO_nondetMemoryStep e
          | exact noDivSO_memcmpStep e
      exact h.1
  resume fr r o := (IR.sem_total semCfg m).resume fr r o

/-! ## `Clean` along the big step -/

/-- **`Clean` is a frame invariant** of the adapter: every primitive keeps it (`pres_init`,
`pres_fstep`, `pres_resume`), every outcome allowed. -/
def cleanInv (cfg : Config) (m : Module) : FrameInv Sound.DivOK Unit (sem cfg m) anyE where
  pre _ _ _ s _ := Clean s
  post _ _ _ _ s _ := Clean s
  frame _ _ _ _ s _ := Clean s
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := (pres_init cfg m c).triple
  fstep _ _ fr :=
    ⟨fun o s hh hs => Triple.entails_wp_of_post (pres_fstep cfg m fr).triple (fun x o s h hx => by
      match x with
      | .inl _ => exact hx
      | .inr (.inl _) => exact hx
      | .inr (.inr (_, _)) =>
        simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
          ofProp_prop_eq]
        exact ⟨trivial, hx⟩) o s hh hs⟩
  resume _ _ fr _ r _ := ⟨fun o s hh hs => Triple.entails_wp_of_post (pres_resume cfg m fr r).triple
    (fun x _ _ _ hx => by cases x <;> exact hx) o s hh hs⟩
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

theorem call_clean (cfg : Config) (m : Module) (c : CallTarget) :
    Triple (callBig (sem cfg m) c) (fun _ s _ => Clean s) (fun _ _ s _ => Clean s) anyE :=
  (cleanInv cfg m).callBig () c

/-! ## From the big step to the machine run -/

/-- No bad outcome: what a big-step obligation proves (partial correctness). -/
abbrev NoBad : SemM.EPost Outcome St Event := ((fun e _ _ => e.isBad = false), DivPost.partial)

/-- The start frame's exit processing in the adapter is `IR`'s (`exitStep`). -/
theorem fstep_exit (cfg : Config) (m : Module) (e : EnvFrame) (how : EnvExit)
    (he : e.exit = some how) : (sem cfg m).fstep (.env e) = exitStep m e how := by
  show (if e.exit.isSome then (IR.sem semCfg m).fstep (.env e) else _) = _
  rw [he]
  show envStep semCfg m e = _
  unfold envStep; rw [he]

/-- **The start frame after `main` returned `v`, with no exit handler**: it returns `v`. -/
theorem runM_rootStack_ret (cfg : Config) (m : Module) (v : Val) (o : Orc) {s : St}
    (hs : s.atexit.handlers = []) :
    (runM (sem cfg m) (.ret (.ret v) rootStack)).run o s =
      .ret [] (.ok (.ret v), s.setAtexit { s.atexit with exiting := true }) := by
  rw [runM_unfold, rootStack, mstep_ret_cons]
  show ((retK [] <$> EnvFrame.resume EnvFrame.start (.ret v)) >>= kont (runM (sem cfg m))).run o s
    = _
  simp only [EnvFrame.resume, EnvFrame.start, map_bind, bind_assoc, map_pure, pure_bind, retK_inl,
    kont_inl]
  rw [runM_unfold, mstep_exec, fstep_exit cfg m _ (.ret v) rfl]
  simp only [exitStep, bind_assoc, map_bind]
  rw [run_bind_ret (show (modify fun s : St => s.setAtexit { s.atexit with exiting := true } :
      M PUnit).run o s = .ret [] (.ok ⟨⟩, _) from rfl),
    run_bind_ret (show (get : M St).run o _ = .ret [] (.ok _, _) from rfl)]
  simp only [St.atexit_setAtexit, hs, map_pure, pure_bind, execK_ret, kont_inl, runM_ret_nil,
    SemM.run_pure]

/-- **An exception out of `main`** emits `Event.signaled 6` and ends the run with `Outcome.trap`. -/
theorem runM_rootStack_unwind (cfg : Config) (m : Module) (p : Val) (o : Orc) (s : St) :
    (runM (sem cfg m) (.ret (.unwind p) rootStack)).run o s =
      .ret [.signaled 6] (.error .trap, s) := by
  rw [runM_unfold, rootStack, mstep_ret_cons]
  show ((retK [] <$> EnvFrame.resume EnvFrame.start (.unwind p)) >>=
    kont (runM (sem cfg m))).run o s = _
  simp only [EnvFrame.resume, EnvFrame.start]
  rfl

theorem machine_run (cfg : Config) (m : Module) (o : Orc) (x : MState CallTarget CallFrame Ret)
    (s : St) : iter (machine cfg m o) (x, s) = (runM (sem cfg m) x).run o s :=
  (SemM.run_iter _ o x s).symm

/-- The start frame, given the entry function's result, from a `Clean` state: no bad outcome. -/
theorem runGood_rootStack (cfg : Config) (m : Module) (o : Orc) (r : Ret) {s : St}
    (hs : Clean s) : RunGood (iter (machine cfg m o) (.ret r rootStack, s)) := by
  rw [machine_run]
  cases r with
  | ret v => rw [runM_rootStack_ret cfg m v o (handlers_of_clean hs)]; trivial
  | unwind p => rw [runM_rootStack_unwind]; rfl

/-- **The run from main's call is good**: the big-step call ends with no bad outcome (`body`) in
a `Clean` state (`call_clean`), and the start frame then returns. -/
theorem runGood_of_call (cfg : Config) (m : Module) (o : Orc) (c : CallTarget) {s : St}
    {Pre : St → Prop} (hpre : Pre s) (hc : Clean s)
    (body : Triple (callBig (sem cfg m) c) (fun _ s _ => Pre s) (fun _ _ _ _ => True) NoBad) :
    RunGood (iter (machine cfg m o) (.call c rootStack, s)) := by
  rw [machine_run, rootStack, runM_call_cons, SemM.run_bind]
  have hb := body.le_wp o s [] hpre
  have hk := (call_clean cfg m c).le_wp o s [] hc
  rw [SemM.wp_eq] at hb hk
  revert hb hk
  cases (callBig (sem cfg m) c).run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    intro hb hk
    cases r with
    | ok r =>
      rw [T.ret_bind, runGood_prepend]
      have := runGood_rootStack cfg m o r hk
      rw [machine_run] at this
      exact this
    | error e => exact hb
  | div t => intro _ _; trivial

/-! ## The SV-COMP properties from a big-step obligation -/

/-- **A step from a configuration whose run is good is a good step**, given rule 2. -/
theorem goodStep_of_runGood (cfg : Config) (m : Module) (o : Orc) {x : MCfg}
    (h : RunGood (iter (machine cfg m o) x)) : GoodStep cfg m o x := by
  obtain ⟨es, r, hs⟩ : ∃ es r, machine cfg m o x = .ret es r := by
    unfold machine; rw [SemM.cstep_mstep_at]
    exact SemT.stepNoDiv_mstep ((sem_total cfg m).at o) x
  exact ⟨es, r, hs, goodEnd_of_runGood _ h hs⟩

/-- **The monitored target is never reached on a good run**: entering it is
`unsupported entryFailure`, a bad outcome. -/
theorem atTarget_false_of_good {m : Module} {target : String} {o : Orc} {x : MCfg}
    (h : GoodStep { target } m o x) : atTarget m target x = false := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | call c st =>
    cases ht : targetCall m target c
    · simp [atTarget, ht]
    · exfalso
      obtain ⟨es, r, hs, hg⟩ := h
      have hrun : (mstep (sem { target } m) (.call c st)).run o s =
          .ret [] (.error (.unsupported entryFailure), s) := by
        show ((fun fr => _) <$> (do
          if ({ target } : Config).property == Property.unreachCall && targetCall m target c then
            unsupported entryFailure
          IR.init semCfg m c)).run o s = _
        simp only [ht, Bool.and_true]
        rfl
      simp only [machine, SemM.cstep, hrun, T.map_ret, route] at hs
      cases hs
      exact absurd (hg _ _ rfl) (by simp [Outcome.isBad])
  | exec _ _ => rfl
  | ret _ _ => rfl

/-- **The big-step obligation of a task**: admission, an initialisation that ends in `Init`, and
the big-step call of `main` from `Init` with no bad outcome (partial correctness: divergence and
`exit`, `abort`, out-of-memory are allowed). It is a contract on `callBig (sem cfg m)`, the call the
program logic's `fnBody`/`runBM` unfold (`SvComp.call_fn`). -/
structure BigStepSafe (cfg : Config) (m : Module) (main : FnId) (Init : St → Prop) : Prop where
  admitted : admitModule cfg m = .ok main
  init : TST (· = St.init) (IR.initModule m) (fun _ s => Init s)
  body : Triple (callBig (sem cfg m) ⟨.fn main, [], [], {}⟩) (fun _ s _ => Init s)
    (fun _ _ _ _ => True) NoBad

/-- Module initialisation from the start state ends in a `Clean` state. -/
theorem initModule_clean (m : Module) {o : Orc} {l : List Event} {s : St} {u : Unit}
    (h : (IR.initModule m).run o St.init = .ret l (.ok u, s)) : Clean s := by
  have := (keeps_clean (tk_initModule (w := mainWho) m)).run o St.init clean_init
  rw [h] at this; exact this

/-- What the setup computes: initialisation, then the call of `main`. -/
theorem setup_run {m : Module} {main : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (h : (setup m main).run o St.init = .ret l (.ok c, s)) :
    c = ⟨.fn main, [], [], {}⟩ ∧ ∃ l' u, (IR.initModule m).run o St.init = .ret l' (.ok u, s) := by
  simp only [setup, Exec.callSetup, SemM.run_bind] at h
  cases hi : (IR.initModule m).run o St.init with
  | div t => rw [hi] at h; cases h
  | ret l' p =>
    obtain ⟨r, s'⟩ := p
    rw [hi] at h
    cases r with
    | error e => simp at h
    | ok u =>
      simp only [T.ret_bind, SemM.run_pure, T.prepend_ret, T.ret.injEq, Prod.mk.injEq,
        Except.ok.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨rfl, l', u, rfl⟩

/-- Initialisation succeeds at every oracle (`TST`), with no bad outcome. -/
theorem initialized_of_tst {m : Module} {main : FnId} {Init : St → Prop}
    (h : TST (· = St.init) (IR.initModule m) (fun _ s => Init s)) : Initialized m main := by
  intro o
  have hw := h.le_wp o St.init [] rfl
  rw [SemM.wp_eq] at hw
  simp only [setup, Exec.callSetup, SemM.run_bind]
  revert hw
  cases (IR.initModule m).run o St.init with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok u => intro _; exact ⟨_, _, _, rfl, fun e he => by cases he⟩
    | error e => intro hw; exact hw.elim
  | div t => intro hw; exact hw.elim

/-- The obligation makes every run from the call of `main` good. -/
theorem runGood_of_bigStep {cfg : Config} {m : Module} {main : FnId} {Init : St → Prop}
    (h : BigStepSafe cfg m main Init) {o : Orc} {c : CallTarget} {s : St} {events : List Event}
    (hs : (setup m main).run o St.init = .ret events (.ok c, s)) :
    Clean s ∧ RunGood (iter (machine cfg m o) (.call c rootStack, s)) := by
  obtain ⟨rfl, l', u, hi⟩ := setup_run hs
  have hinit : Init s := by
    have hw := h.init.le_wp o St.init [] rfl
    rw [SemM.wp_eq, hi] at hw
    exact hw
  have hc := initModule_clean m hi
  exact ⟨hc, runGood_of_call cfg m o _ hinit hc h.body⟩

/-- **unreach-call from the big-step obligation.** -/
theorem unreachCall_of_bigStep {m : Module} {target : String} {main : FnId} {Init : St → Prop}
    (h : BigStepSafe { target } m main Init) : UnreachCall m target := by
  refine ⟨main, h.admitted, initialized_of_tst h.init, fun o c s events hs t x hp => ?_⟩
  rw [machineStep_eq] at hp
  have hg := goodStep_of_runGood _ m o
    (runGood_of_prefix _ hp (runGood_of_bigStep h hs).2)
  exact ⟨atTarget_false_of_good hg, hg⟩

/-- **An overflowing signed operation is never executed on a good run**: under no-overflow the
frame step observes it first and ends the run with `unsupported overflowFailure`, a bad
outcome. -/
theorem overflowAt_false_of_good {m : Module} {o : Orc} {x : MCfg}
    (h : GoodStep ovConfig m o x) : overflowAt m x = false := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | exec fr st =>
    cases fr with
    | fn fr =>
      cases hv : ovFrame m fr with
      | overflow =>
        exfalso
        obtain ⟨es, r, hs, hg⟩ := h
        have hrun : (mstep (sem ovConfig m) (.exec (.fn fr) st)).run o s =
            .ret [] (.error (.unsupported overflowFailure), s) := by
          show (execK st <$> fnStepOv semCfg m fr).run o s = _
          simp only [fnStepOv, hv, ovGuard]
          rfl
        simp only [machine, SemM.cstep, hrun, T.map_ret, route] at hs
        cases hs
        exact absurd (hg _ _ rfl) (by simp [Outcome.isBad])
      | _ => simp [overflowAt, hv]
    | env e => rfl
  | call _ _ => rfl
  | ret _ _ => rfl

/-- **no-overflow from the big-step obligation.** -/
theorem noOverflow_of_bigStep {m : Module} {main : FnId} {Init : St → Prop}
    (h : BigStepSafe ovConfig m main Init) : NoOverflow m := by
  refine ⟨main, h.admitted, initialized_of_tst h.init, fun o c s events hs t x hp => ?_⟩
  rw [machineStep_eq] at hp
  have hg := goodStep_of_runGood _ m o
    (runGood_of_prefix _ hp (runGood_of_bigStep h hs).2)
  exact ⟨overflowAt_false_of_good hg, hg⟩

/-- **valid-memsafety from the big-step obligation**: no UB and no unsupported step along any
prefix (`GoodStep`), and no heap block ever (`NoHeap`, `Clean` along every prefix). -/
theorem validMemSafety_of_bigStep {m : Module} {main : FnId} {Init : St → Prop}
    (h : BigStepSafe memConfig m main Init) : ValidMemSafety m := by
  have good : ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
      ∀ t x, TStep.Star (SemM.machineStep (sem memConfig m) o) (.call c rootStack, s) t x →
        GoodStep memConfig m o x := fun o c s events hs t x hp => by
    rw [machineStep_eq] at hp
    exact goodStep_of_runGood _ m o (runGood_of_prefix _ hp (runGood_of_bigStep h hs).2)
  refine ⟨main, h.admitted, initialized_of_tst h.init, ?_, ?_, good⟩
  · intro o c s events hs t x hp es why final hub
    obtain ⟨es', r, hr, hg⟩ := good o c s events hs t x hp
    rw [hr] at hub
    cases hub
    exact absurd (hg _ _ rfl) (by simp [Outcome.isBad])
  · intro o c s events hs t x hp
    exact noHeap_of_clean (clean_of_prefix memConfig m o hp (runGood_of_bigStep h hs).1)

end SvComp
