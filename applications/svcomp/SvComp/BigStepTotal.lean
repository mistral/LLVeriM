import SvComp.BigStep
import SvComp.Termination

/-!
# The big-step face of `termination`

`Terminates` (`SvComp/Termination.lean`) asks, at every oracle, that the machine run of `main`
halt after finitely many steps at an end termination allows. A proof works on the big-step call of
`main` (`callBig`, what `fnBody`/`runBM` and the walks unfold), like the safety properties
(`SvComp/BigStep.lean`). The bridge is adequacy at fixed oracles (`FVM.Core.Effects.Adequacy`):

* **A total-correctness triple rules out divergence**: its divergence postcondition is
  `DivPost.total` (`False`), so the big step returns at every oracle (`.ret`, never `.div`).
* **A big step that returns is a finite run of the machine** (`TStep.halts_of_run`, under rule 2,
  `sem_total`): finitely many steps, each a terminating primitive.
* **Its outcome is allowed**: the triple's outcome postcondition is `TermOK` (no `termBad` outcome:
  no UB, no unsupported step, no `oom`).
* **The start frame then returns** (`runM_rootStack_ret`): with no exit handler registered
  (`Clean`), `main`'s result ends the run.

The obligation is `BigStepTerminates`: admission, an initialisation that ends in `Init`, and the
triple `⦃Init⦄ call main ⦃True; (TermOK, DivPost.total)⦄`.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-- **No outcome termination rules out, and no divergence**: the exception postcondition of a
termination proof. -/
abbrev TermOK : SemM.EPost Outcome St Event :=
  ((fun e _ _ => Outcome.termBad e = false), DivPost.total)

/-- **The big-step obligation of a termination task**: admission for termination, an
initialisation that ends in `Init` at every oracle, and total correctness of the big-step call of
`main` from `Init` with no outcome termination rules out. -/
structure BigStepTerminates (m : Module) (main : FnId) (Init : St → Prop) : Prop where
  admitted : admitModule termConfig m = .ok main
  init : TST (· = St.init) (IR.initModule m) (fun _ s => Init s)
  body : Triple (callBig (sem termConfig m) ⟨.fn main, [], [], {}⟩) (fun _ s _ => Init s)
    (fun _ _ _ _ => True) TermOK

/-! ## Finite runs of the machine -/

/-- **The run from `main`'s call halts well**: the big-step call returns at the oracle with no
`termBad` outcome (`body`), in a `Clean` state (`call_clean`), and the start frame returns. -/
theorem terminates_of_call (m : Module) (o : Orc) (c : CallTarget) {s : St} {Pre : St → Prop}
    (hpre : Pre s) (hc : Clean s)
    (body : Triple (callBig (sem termConfig m) c) (fun _ s _ => Pre s) (fun _ _ _ _ => True)
      TermOK) :
    (SemM.machineStep (sem termConfig m) o).Terminates
      (BadOutcome fun e => Outcome.termBad e = true) (.call c rootStack, s) := by
  have hb := body.le_wp o s [] hpre
  have hk := (call_clean termConfig m c).le_wp o s [] hc
  rw [SemM.wp_eq] at hb hk
  suffices H : ∀ l y, iter (machine termConfig m o) (.call c rootStack, s) = .ret l y →
      ¬ BadOutcome (fun e => Outcome.termBad e = true) y by
    cases hr : iter (machine termConfig m o) (.call c rootStack, s) with
    | ret l y =>
      refine ⟨l, y, ?_, H l y hr⟩
      rw [machineStep_eq]
      exact halts_toTStep_of_iter hr
    | div t =>
      exfalso
      rw [machine_run, rootStack, runM_call_cons, SemM.run_bind] at hr
      revert hb hk hr
      cases (callBig (sem termConfig m) c).run o s with
      | div t' => intro hb; exact hb.elim
      | ret l p =>
        obtain ⟨r, s'⟩ := p
        intro _ hk hr
        cases r with
        | ok r =>
          rw [T.ret_bind] at hr
          cases r with
          | ret v =>
            dsimp only at hr
            rw [← rootStack, runM_rootStack_ret termConfig m v o (handlers_of_clean hk)] at hr
            cases hr
          | unwind p =>
            dsimp only at hr; rw [← rootStack, runM_rootStack_unwind] at hr; cases hr
        | error e => cases hr
  intro l y hr
  rw [machine_run, rootStack, runM_call_cons, SemM.run_bind] at hr
  revert hb hk hr
  cases (callBig (sem termConfig m) c).run o s with
  | div t' => intro hb; exact hb.elim
  | ret l' p =>
    obtain ⟨r, s'⟩ := p
    intro hb hk hr
    cases r with
    | ok r =>
      rw [T.ret_bind] at hr
      cases r with
      | ret v =>
        dsimp only at hr
        rw [← rootStack, runM_rootStack_ret termConfig m v o (handlers_of_clean hk)] at hr
        cases hr; exact id
      | unwind p =>
        dsimp only at hr; rw [← rootStack, runM_rootStack_unwind] at hr
        cases hr; simp [BadOutcome, Outcome.termBad, Outcome.isBad]
    | error e =>
      cases hr
      simp [BadOutcome, hb]

/-- Initialisation succeeds at every oracle (`TST`), with no `termBad` outcome. -/
theorem termInitialized_of_tst {m : Module} {main : FnId} {Init : St → Prop}
    (h : TST (· = St.init) (IR.initModule m) (fun _ s => Init s)) : TermInitialized m main := by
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

/-- **Termination from the big-step obligation.** -/
theorem terminates_of_bigStep {m : Module} {main : FnId} {Init : St → Prop}
    (h : BigStepTerminates m main Init) : Terminates m := by
  refine ⟨main, h.admitted, termInitialized_of_tst h.init, fun o c s events hs => ?_⟩
  obtain ⟨rfl, l', u, hi⟩ := setup_run hs
  have hinit : Init s := by
    have hw := h.init.le_wp o St.init [] rfl
    rw [SemM.wp_eq, hi] at hw
    exact hw
  exact terminates_of_call m o _ hinit (initModule_clean m hi) h.body

end SvComp
