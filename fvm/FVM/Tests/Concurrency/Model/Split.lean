import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.Split`

`cons_iff_built_pre` on SC's split form; and a split model whose whole-run part is not
prefix-closed, where checking `pre ∧ fin` at every step builds nothing although the graph is
consistent, while building under `pre` and checking `fin` at the end is exact.
-/

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency Graph SplitModel

example : G0.Wf ∧ (SC.split .forbidden : SplitModel Mo Nat Nat Empty).cons G0 :=
  ⟨G0_wf, G0_sc, trivial⟩

example : Built (SC.split .forbidden : SplitModel Mo Nat Nat Empty).preModel G0 :=
  ((cons_iff_built_pre G0).mp ⟨G0_wf, G0_sc, trivial⟩).1

/-- a whole-run part that is not prefix-closed: at least three events -/
def bigFin (G : Gr) : Prop := 3 ≤ G.size

abbrev bigSplit : SplitModel Mo Nat Nat Empty := .ofCat .forbidden SC.cat bigFin

theorem G0_big : bigSplit.cons G0 := ⟨G0_sc, show 3 ≤ G0.size by decide⟩

/-- `G0` is built under `pre` and passes `fin` at the end. -/
example : Built bigSplit.preModel G0 ∧ bigSplit.fin G0 :=
  (cons_iff_built_pre G0).mp ⟨G0_wf, G0_big⟩

/-- A built graph starts from a consistent graph with no event. -/
theorem built_base {m : GraphModel Mo Nat Nat Empty} {G : Gr} (h : Built m G) :
    ∃ E : Gr, E.size = 0 ∧ m.cons E := by
  induction h with
  | empty hs _ hc => exact ⟨_, hs, hc⟩
  | add _ _ _ _ _ _ ih => exact ih

/-- Checking `pre ∧ fin` at every step builds nothing: the empty graph fails `fin`. -/
example : ¬ Built bigSplit.toModel G0 := fun h => by
  obtain ⟨E, hE, hc⟩ := built_base h
  have : 3 ≤ E.size := hc.2
  omega

/-- Building under the whole model builds under `pre`. -/
example (G : Gr) (h : Built bigSplit.toModel G) : Built bigSplit.preModel G := Built.toPre h

end FVM.Tests.Concurrency.Model
