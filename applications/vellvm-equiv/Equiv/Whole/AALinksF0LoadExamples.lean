import Equiv.Whole.AALinksF0Load
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.GlueF6FullExamples
import Equiv.Whole.F6EntryF0Examples
import Equiv.Whole.RelF6ReadersAALiftExamples

/-!
# Rule 6 for `AALinksF0Load` (composition check)

`loadFragHead_RA_ret1` instantiates the hFHR producer at the concrete admitted program `ret1.ll`
(`inF6_ret1`, `runHypF6AA_ret1`). It is a **composition check only**: `ret1.ll` reaches no load
head, so `LoadFragHead` holds there vacuously. The reached relocated load instance at `F0 p`
(`LoadLinkHead (RA p)` at a reached load head reading a pointer byte of a malloc(8) block at 8 mod 16)
and its mutation (an `R` containing an id observed at the head that is not `RelocAid`) are outside
the scope of this composition check.

`F0_entry_unlogged` / `not_pointwise_F0` (mutation, proved here): the link with its log guard dropped
fails. At every program with an entry, `F0 p`'s own entry position is reached and has an empty log, so
no id is `RelocAid` there; the pointwise link `∀ x, Reach6 p (F0 p) x → ∀ aid, R aid → RelocAid x aid`
is false at every non-empty `R` (in particular at `RA p ∪ {aid}` for an id not yet logged). The guarded
form that `loadLinkHead_RA` consumes, `RelocLogged R x` (`relocLogged_F0`), holds at the same position
(`relocLogged_F0_entry`): it only speaks about logged ids. `not_pointwise_F0_ret1` is the concrete
instance on `ret1.ll`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0LoadExamples

set_option autoImplicit false

/-- The hFHR producer at `ret1.ll` (vacuous: no load head is reached). -/
theorem loadFragHead_RA_ret1 :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (Equiv.Whole.GlueF6AALeaves.RA Equiv.Whole.ExamplesRunF1.ret1P)
      Equiv.Whole.ExamplesRunF1.ret1P (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.ExamplesRunF1.ret1P) :=
  Equiv.Whole.AALinksF0Load.loadFragHead_RA_of_runHyp Equiv.Whole.GlueF6FullExamples.inF6_ret1
    Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1

/-- At every program with an entry, `F0 p` has a reached position with an empty log (the chosen
entry's own position). -/
theorem F0_entry_unlogged {p : Equiv.Fragment.Prog} (h : ∃ e, Equiv.Whole.F6.Entry6 p e) :
    ∃ x, Equiv.Whole.F6.Reach6 p (Equiv.Whole.F6EntryF0.F0 p) x ∧ ∀ aid, x.log aid = none := by
  obtain ⟨he, hF⟩ := Equiv.Whole.F6EntryF0.F0_spec h
  refine ⟨_, hF ▸ Equiv.Whole.F6EntryF0Examples.reach6_of_entry6 he, fun aid => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := he.2.1
  rw [hx]

/-- **Mutation (proved here)**: the link with the log guard dropped. At every non-empty `R` the pointwise
link `∀ x, Reach6 p (F0 p) x → ∀ aid, R aid → RelocAid x aid` fails, at `F0 p`'s entry position. -/
theorem not_pointwise_F0 {p : Equiv.Fragment.Prog} (h : ∃ e, Equiv.Whole.F6.Entry6 p e)
    {R : N → Prop} {aid : N} (hR : R aid) :
    ¬ ∀ x, Equiv.Whole.F6.Reach6 p (Equiv.Whole.F6EntryF0.F0 p) x →
      ∀ a, R a → Equiv.Whole.F6FullAA.RelocAid x a := by
  intro hl
  obtain ⟨x, hx, h0⟩ := F0_entry_unlogged h
  obtain ⟨le, hle, -⟩ := hl x hx aid hR
  rw [h0] at hle; cases hle

/-- **Control**: the guarded link `loadLinkHead_RA` consumes, `RelocLogged (RA p)`, holds at that same
position (`relocLogged_F0`), at `RA p` and at any `R`: the empty log makes it vacuous there. -/
theorem relocLogged_F0_entry {p : Equiv.Fragment.Prog} (h : ∃ e, Equiv.Whole.F6.Entry6 p e)
    (R : N → Prop) :
    ∃ x, Equiv.Whole.F6.Reach6 p (Equiv.Whole.F6EntryF0.F0 p) x ∧
      Equiv.Whole.AARelocSink.RelocLogged R x := by
  obtain ⟨x, hx, h0⟩ := F0_entry_unlogged h
  exact ⟨x, hx, fun a _ hs => by rw [h0] at hs; cases hs⟩

/-- `ret1.ll` has an entry (`reach6_main0_entry`). -/
theorem ret1_entry : ∃ e, Equiv.Whole.F6.Entry6 Equiv.Whole.ExamplesRunF1.ret1P e := by
  obtain ⟨F, hF⟩ := Equiv.Whole.RelF6.ReadersAALiftExamples.not_pointwise_ret1
  refine Classical.byContradiction fun hne => hF fun x hx => ?_
  obtain ⟨e, he, -⟩ := Equiv.Whole.F6EntryF0Examples.entry6_of_reach6 hx
  exact absurd ⟨e, he⟩ hne

/-- **Mutation on `ret1.ll`**: at `RA ret1P ∪ {0}` the pointwise link fails at `F0 ret1P`. -/
theorem not_pointwise_F0_ret1 :
    ¬ ∀ x, Equiv.Whole.F6.Reach6 Equiv.Whole.ExamplesRunF1.ret1P
        (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.ExamplesRunF1.ret1P) x →
      ∀ a, (Equiv.Whole.GlueF6AALeaves.RA Equiv.Whole.ExamplesRunF1.ret1P a ∨ a = 0) →
        Equiv.Whole.F6FullAA.RelocAid x a :=
  not_pointwise_F0 ret1_entry (Or.inr rfl)

end Equiv.Whole.AALinksF0LoadExamples
