import FVM.Core.Effects.SafeRun
import FVM.Core.Trace.StepTermination

/-!
# Termination at every oracle (docs: effects layer, "Proving termination")

`Terminates F bad x₀`: at every oracle, the run of the machine of the frame semantics `F` from the
configuration and state `x₀` halts, and not with an outcome that `bad` picks (`BadOutcome`). It is
the trace layer's termination of a step sequence (`TStep.Terminates`; docs: trace layer,
"Terminating step sequences") on the machine's event step at each oracle (`SemM.machineStep F o`),
so it holds whichever way the internal choices and the environment's answers go (docs: effects
layer, "Internal choices and environment answers"). A language's termination claim is an instance:
it names the outcomes that are bad for it, which should include the exhaustion of a resource (docs:
effects layer, "Proving termination").

**Its relation to the other judgements** (with primitives that never diverge where a big step is
involved, `FrameSem.PrimsNoDivAll`):

* **total correctness** (`terminates_iff_wp_total`): from a call on the empty stack, termination is
  exactly a total-correctness `wp` on the big step at every oracle, whose outcome postcondition
  excludes the bad outcomes; so every total rule of the program-logic and machine layers proves it
  (`Terminates.of_wp_total`, `Terminates.of_triple`). At one oracle it holds from any history
  (`machineStep_terminates_iff_wp_total`), such as the events of a setup that ran before the call;
* **divergence** (`terminates_iff_not_diverges`): termination is, at every oracle, no divergence,
  silent or with events, and no halt with a bad outcome;
* **safe runs** (`SafeRun.of_terminates`): a terminating run is safe when the ends that its safety
  claim counts against it, bad outcomes and ends that leave live activations, are bad for
  termination too. The converse fails: a run that emits forever may be safe.

**Refuting termination** needs one oracle: a run at one oracle that halts with a bad outcome
(`not_terminates_of_halts`) or diverges (`not_terminates_of_diverges`) refutes it, and the trace
layer's check at one oracle finds both, a lasso for a divergence
(`not_terminates_of_check_bad`, `not_terminates_of_check_lasso`). A check that halts well proves
termination at its oracle only.

**Credits.** Total correctness under nondeterminism, a postcondition reached and termination
guaranteed whichever way each choice goes, is Dijkstra's (1975) weakest precondition for guarded
commands; termination with every oracle's choices follows it (docs: credits, "The effects layer").
-/

open Std.WP

namespace FVM

section Terminates

variable {ε σ E C Fr R : Type}

/-- **An end with a bad outcome**: the run ended with an outcome `e` that `bad` picks. An end with
a result is never bad. -/
def BadOutcome (bad : ε → Prop) : Except ε R × σ → Prop
  | (.error e, _) => bad e
  | (.ok _, _) => False

instance (bad : ε → Prop) [DecidablePred bad] : DecidablePred (BadOutcome (R := R) (σ := σ) bad)
  | (.error e, _) => inferInstanceAs (Decidable (bad e))
  | (.ok _, _) => inferInstanceAs (Decidable False)

/-- An end that is bad with fewer outcomes counted bad is bad with more. -/
theorem BadOutcome.mono {bad bad' : ε → Prop} (hb : ∀ e, bad' e → bad e) :
    ∀ y : Except ε R × σ, BadOutcome bad' y → BadOutcome bad y
  | (.error e, _) => hb e
  | (.ok _, _) => id

/-- **Termination of the machine of `F` from `x₀`**: at every oracle, the run halts with no outcome
that `bad` picks, the trace layer's `TStep.Terminates` on the machine's event step at that
oracle. -/
def Terminates (F : FrameSem (SemM ε σ E) C Fr R) (bad : ε → Prop)
    (x₀ : MState C Fr R × σ) : Prop :=
  ∀ o, (SemM.machineStep F o).Terminates (BadOutcome bad) x₀

variable {F : FrameSem (SemM ε σ E) C Fr R} {bad : ε → Prop} {x₀ : MState C Fr R × σ}

/-- Termination with more outcomes counted bad gives termination with fewer. -/
theorem Terminates.mono {bad' : ε → Prop} (hb : ∀ e, bad' e → bad e) (h : Terminates F bad x₀) :
    Terminates F bad' x₀ :=
  fun o => (h o).mono (BadOutcome.mono hb)

/-! ## Termination and divergence -/

/-- **Termination is, at every oracle, the absence of divergence and of a halt with a bad
outcome.** -/
theorem terminates_iff_not_diverges :
    Terminates F bad x₀ ↔ ∀ o, ¬ (SemM.machineStep F o).Diverges x₀ ∧
      ¬ ∃ t e s, (SemM.machineStep F o).Halts x₀ t (.error e, s) ∧ bad e := by
  refine forall_congr' fun o => TStep.terminates_iff.trans (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro h ⟨t, e, s, hh, hb⟩
    exact h t _ hh hb
  · rintro h t ⟨_ | _, s⟩ hh hb
    · exact h ⟨t, _, s, hh, hb⟩
    · exact hb

/-- **A run at one oracle that halts with a bad outcome refutes termination.** -/
theorem not_terminates_of_halts {o : Orc} {t : List E} {e : ε} {s : σ}
    (hh : (SemM.machineStep F o).Halts x₀ t (.error e, s)) (hb : bad e) : ¬ Terminates F bad x₀ :=
  fun h => (h o).not_bad hh hb

/-- **A run at one oracle that diverges refutes termination**, silently or with events. -/
theorem not_terminates_of_diverges {o : Orc} (hd : (SemM.machineStep F o).Diverges x₀) :
    ¬ Terminates F bad x₀ :=
  fun h => (h o).not_diverges hd

/-- **A check at one oracle that halts with a bad outcome refutes termination.** -/
theorem not_terminates_of_check_bad [DecidableEq (MState C Fr R × σ)] {o : Orc} {fuel : Nat}
    {e : ε} {s : σ} (h : (SemM.machineStep F o).check fuel x₀ = .halts (.error e, s))
    (hb : bad e) : ¬ Terminates F bad x₀ :=
  fun ht => TStep.not_terminates_of_check_bad (bad := BadOutcome bad) h hb (ht o)

/-- **A check at one oracle that finds a lasso refutes termination.** -/
theorem not_terminates_of_check_lasso [DecidableEq (MState C Fr R × σ)] {o : Orc}
    {fuel lead n : Nat} (h : (SemM.machineStep F o).check fuel x₀ = .lasso lead n) :
    ¬ Terminates F bad x₀ :=
  fun ht => TStep.not_terminates_of_check_lasso h (ht o)

/-! ## Total correctness -/

/-- **A call whose big step meets a total-correctness `wp` at one oracle terminates there**: with
primitives that never diverge and an outcome postcondition that excludes the bad outcomes, the
machine's step sequence at `o` from the call on the empty stack terminates. The history may be any,
such as the events of a setup that ran before the call. -/
theorem machineStep_terminates_of_wp_total (hF : F.PrimsNoDivAll) {c : C} {o : Orc} {s : σ}
    {h : List E} {Q : R → SemM.Assn σ E} {EU : ε → σ → List E → Prop}
    (hEU : ∀ e s t, EU e s t → ¬ bad e) (hw : wp (callBig F c) Q (EU, DivPost.total) o s h) :
    (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c [], s) := by
  rw [SemM.wp_eq] at hw
  revert hw
  cases hr : (callBig F c).run o s with
  | div t => exact False.elim
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    intro hw
    have hh : (SemM.machineStep F o).Halts (.call c [], s) l (r, s') := by
      rw [SemM.run_eq_semB, callBig_run_reader] at hr
      exact (SemT.callBig_ret_iff (hF.at o) c s l (r, s')).mp hr
    refine ⟨l, (r, s'), hh, ?_⟩
    cases r with
    | ok a => exact id
    | error e => exact hEU e s' (h ++ l) hw

/-- **A call that terminates at one oracle meets the total-correctness `wp` there**, with
primitives that never diverge, at any history, with the outcome postcondition `¬ bad e` and no
normal postcondition. -/
theorem wp_total_of_machineStep_terminates (hF : F.PrimsNoDivAll) {c : C} {o : Orc} {s : σ}
    (h : List E) (ht : (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c [], s)) :
    wp (callBig F c) (fun _ _ _ _ => True) ((fun e _ _ => ¬ bad e), DivPost.total) o s h := by
  obtain ⟨t, r, hh, hr⟩ := ht
  have hrun : (callBig F c).run o s = .ret t r := by
    rw [SemM.run_eq_semB, callBig_run_reader]
    exact (SemT.callBig_ret_iff (hF.at o) c s t r).mpr hh
  rw [SemM.wp_eq, hrun]
  obtain ⟨_ | _, s'⟩ := r
  · exact hr
  · trivial

/-- **Termination of a call at one oracle is total correctness of its big step there**, when the
primitives never diverge, at any history: the `wp` with the divergence postcondition
`DivPost.total` and the outcome postcondition `¬ bad e`. -/
theorem machineStep_terminates_iff_wp_total (hF : F.PrimsNoDivAll) {c : C} {o : Orc} {s : σ}
    (h : List E) :
    (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c [], s) ↔
      wp (callBig F c) (fun _ _ _ _ => True) ((fun e _ _ => ¬ bad e), DivPost.total) o s h :=
  ⟨wp_total_of_machineStep_terminates hF h, machineStep_terminates_of_wp_total hF fun _ _ _ => id⟩

/-- **Termination from a total-correctness `wp` on the big step**: when the primitives never
diverge, a `wp` of the call at every oracle, with the divergence postcondition `DivPost.total` and
an outcome postcondition that excludes the bad outcomes, makes the machine's run from the call on
the empty stack halt with no bad outcome. Its normal postcondition may be any. -/
theorem Terminates.of_wp_total (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ} {Q : R → SemM.Assn σ E}
    {EU : ε → σ → List E → Prop} (hEU : ∀ e s t, EU e s t → ¬ bad e)
    (h : ∀ o, wp (callBig F c) Q (EU, DivPost.total) o s₀ []) :
    Terminates F bad (.call c [], s₀) :=
  fun o => machineStep_terminates_of_wp_total hF hEU (h o)

/-- **Termination from a total-correctness triple** of the call, with primitives that never
diverge, whose outcome postcondition excludes the bad outcomes and whose precondition holds at the
start state at every oracle. -/
theorem Terminates.of_triple (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ} {P : SemM.Assn σ E}
    {Q : R → SemM.Assn σ E} {EU : ε → σ → List E → Prop}
    (ht : Triple (callBig F c) P Q (EU, DivPost.total)) (hP : ∀ o, P o s₀ [])
    (hEU : ∀ e s t, EU e s t → ¬ bad e) : Terminates F bad (.call c [], s₀) :=
  Terminates.of_wp_total hF hEU fun o => ht.le_wp o s₀ [] (hP o)

/-- **A terminating call meets the total-correctness `wp`** at every oracle, with the outcome
postcondition `¬ bad e` and no normal postcondition. -/
theorem Terminates.wp_total (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ}
    (h : Terminates F bad (.call c [], s₀)) (o : Orc) :
    wp (callBig F c) (fun _ _ _ _ => True) ((fun e _ _ => ¬ bad e), DivPost.total) o s₀ [] :=
  wp_total_of_machineStep_terminates hF [] (h o)

/-- **Termination from a call is total correctness of the big step**, when the primitives never
diverge: at every oracle, the `wp` with the divergence postcondition `DivPost.total` and the outcome
postcondition `¬ bad e`. -/
theorem terminates_iff_wp_total (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ} :
    Terminates F bad (.call c [], s₀) ↔
      ∀ o, wp (callBig F c) (fun _ _ _ _ => True) ((fun e _ _ => ¬ bad e), DivPost.total) o s₀ [] :=
  forall_congr' fun _ => machineStep_terminates_iff_wp_total hF []

/-! ## Safe runs -/

/-- **A terminating run is safe** when its safety claim's bad outcomes (`bad'`) and its ends that
leave live activations (`leaves`) are bad for termination too: it halts, so no activation diverges
silently, whichever steps count as progress (`prog`), whatever the regions of the requirements
(`stay`) and whichever activations are exempt (`exempt`), and its end returns every live
activation. -/
theorem SafeRun.of_terminates {bad' : ε → Prop} {owes owesReturn : Nat → MState C Fr R × σ → Bool}
    {leaves : Except ε R × σ → Prop} {prog : MState C Fr R × σ → Prop}
    {stay : Nat → MState C Fr R × σ → MState C Fr R × σ → Prop}
    {exempt : Nat → MState C Fr R × σ → Prop} (h : Terminates F bad x₀)
    (hbad : ∀ e, bad' e → bad e) (hleaves : ∀ y, leaves y → BadOutcome bad y) :
    SafeRun F bad' owes owesReturn leaves x₀ prog stay exempt := by
  intro o
  obtain ⟨t, r, hh, hr⟩ := h o
  refine ⟨fun ⟨_, e, _, hh', hb⟩ => (h o).not_bad hh' (hbad e hb),
    fun hv => (h o).not_actSilentDiv (·.1.depth) hv.actSilentDiv, ?_⟩
  exact TStep.not_actNoReturn_of_halts hh fun hl => hr (hleaves r hl)

end Terminates

end FVM
