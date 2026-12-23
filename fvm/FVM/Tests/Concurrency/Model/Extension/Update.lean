import FVM.Libraries.Concurrency.Model.Extension.Update
import FVM.Tests.Concurrency.Model.Sink

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Extension.Update`

* **An update after a write** (`G1`: thread `0` wrote `x := 1`): thread `1` updates `x` from `1`
  to `2`, reading the write, and the graph stays consistent under SC (`ExtOk.update`, `snoc_pre`).
* **An update after a write that is not coherence-maximal is rejected** (`G2`: thread `0` wrote
  `x := 1` then `x := 2`): the update reading `x := 1`, appended coherence-last, breaks
  `atomicity` under SC (`not_pre_snoc_upd`); so does an update
  reading the initial value of `x` after `x := 1` (`snoc_upd_atomicity_none`).
* **The claim holds for the coherence-last update only**: the graph with the same events and
  reads-from, the update placed in coherence between the two writes (`between`), is consistent
  under SC; and the update reading the initial value, placed before `x := 1` (`below`),
  is consistent under SC with initial values; SC rejects an update coherence-before a write that
  every order of `po ∪ rf` puts before it (`lbUpd`). A decoder that offers every
  consistent update value needs keys between and below existing ones: `Rat` has them
  (`DenseKeys`), `Nat` not.
-/

namespace FVM.Tests.Concurrency.Model.Extension.Update

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Sink (G0_live0)

/-- SC with initial values `0`, at the model tests' labels. -/
abbrev scI : SplitModel Mo Nat Nat Empty := SC.splitInit fun _ => 0

/-- No event of a graph joins thread `t`, checked on its events. -/
theorem live_of_events {G : Model.Gr} {t : Nat} (h : ∀ e ∈ G.events, G.lab e ≠ some (.join t)) :
    ∀ a, G.lab a ≠ some (.join t) :=
  fun a ha => h a ((mem_events a).mpr (mem_of_lab ha)) ha

/-! ## An update after a write -/

/-- thread `0` wrote `x := 1`; thread `1` has no event yet -/
abbrev G1 : Model.Gr := mkG [[.wr .rlx 0 1], []] [] []

theorem G1_wf : G1.Wf := wfB_iff.mp (by decide +kernel)
theorem G1_pre : scI.pre G1 :=
  SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel))
theorem G1_live : ∀ a, G1.lab a ≠ some (.join 1) := live_of_events (by decide)

/-- `x := 1` is the coherence-maximal write of `x`. -/
theorem G1_src : ReadSrc (fun _ => 0) G1 0 1 (some ⟨0, 0⟩) := by
  refine .inl ⟨⟨0, 0⟩, rfl, ⟨_, rfl, rfl⟩, rfl, fun b hb => ?_, rfl⟩
  have hb' : ((⟨0, 0⟩ : Eid), b) ∈ ([] : List (Eid × Eid)) := hb
  simp at hb'

/-- **An update reading the coherence-maximal write keeps SC**. -/
example : (G1.snoc 1 (.upd .rlx 0 1 2) (some ⟨0, 0⟩)).Wf ∧
    scI.pre (G1.snoc 1 (.upd .rlx 0 1 2) (some ⟨0, 0⟩)) :=
  snoc_pre G1_wf G1_pre G1_live (ExtOk.update G1_src)

/-! ## An update after a write that is not coherence-maximal -/

/-- thread `0` wrote `x := 1`, then `x := 2`; thread `1` has no event yet -/
abbrev G2 : Model.Gr := mkG [[.wr .rlx 0 1, .wr .rlx 0 2], []] [] [(⟨0, 0⟩, ⟨0, 1⟩)]

theorem G2_wf : G2.Wf := wfB_iff.mp (by decide +kernel)
theorem G2_pre : scI.pre G2 :=
  SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel))

/-- **SC rejects the update reading `x := 1`, appended coherence-last** (`atomicity`). -/
example : ¬ scI.pre (G2.snoc 1 (.upd .rlx 0 1 3) (some ⟨0, 0⟩)) :=
  not_pre_snoc_upd G2_wf rfl (List.mem_singleton.mpr rfl)

/-- **An update reading the initial value of `x` after `x := 1`, appended coherence-last, is
rejected too.** -/
example : ¬ scI.pre (G1.snoc 1 (.upd .rlx 0 0 5) none) := fun h =>
  Cat.not_cons_of_atomicity (by simp [SC.cat])
    (snoc_upd_atomicity_none (G := G1) (w := ⟨0, 0⟩) ⟨_, rfl, rfl⟩ rfl) h.1

/-! ## The update placed between, or below -/

/-- The events and reads-from of `G2` extended by the update reading `x := 1`, the update placed
in coherence right after `x := 1` and before `x := 2`. -/
abbrev between : Model.Gr :=
  mkG [[.wr .rlx 0 1, .wr .rlx 0 2], [.upd .rlx 0 1 3]] [(⟨1, 0⟩, ⟨0, 0⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩)]

/-- The same threads as the rejected extension. -/
example : between.thr = (G2.snoc 1 (.upd .rlx 0 1 3) (some ⟨0, 0⟩)).thr := by decide

/-- The same source for the update. -/
example : between.rf ⟨1, 0⟩ = (G2.snoc 1 (.upd .rlx 0 1 3) (some ⟨0, 0⟩)).rf ⟨1, 0⟩ := by decide

theorem between_wf : between.Wf := wfB_iff.mp (by decide +kernel)

/-- **The update placed between the writes is SC-consistent**: thread `1` runs between thread
`0`'s two writes. -/
theorem between_sc : sc.cons .forbidden between :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The update reading the initial value of `x`, placed in coherence before `x := 1`. -/
abbrev below : Model.Gr := mkG [[.wr .rlx 0 1], [.upd .rlx 0 0 5]] [] [(⟨1, 0⟩, ⟨0, 0⟩)]

theorem below_wf : below.Wf := wfB_iff.mp (by decide +kernel)

/-- Every read of `below` returns `0`. -/
theorem below_initVal : below.InitVal fun _ => 0 := by
  intro r x v _ _ hv
  have hall : ∀ e ∈ below.events, (below.lab e).bind Lab.rval? = none ∨
      (below.lab e).bind Lab.rval? = some 0 := by decide
  cases hl : below.lab r with
  | none => rw [hl] at hv; cases hv
  | some l =>
    rcases hall r ((mem_events r).mpr (mem_of_lab hl)) with h | h <;> rw [h] at hv
    · cases hv
    · exact (Option.some.inj hv).symm

/-- **The update placed before `x := 1` is consistent under SC with initial values.** -/
theorem below_pre : scI.pre below :=
  ⟨cons_of_check (src := .anyValue) (by decide +kernel) (by decide +kernel), below_initVal⟩

/-- **An update below a write that every in-order run logs before it** (load buffering of an
update): thread `1` writes `x := 2`, then `y := 1`; thread `0` reads `y = 1`, then
updates `x` from its initial value `0` to `5`, coherence-before `x := 2`. -/
abbrev lbUpd : Model.Gr :=
  mkG [[.rd .rlx 1 1, .upd .rlx 0 0 5], [.wr .rlx 0 2, .wr .rlx 1 1]] [(⟨0, 0⟩, ⟨1, 1⟩)]
    [(⟨0, 1⟩, ⟨1, 0⟩)]

/-- `x := 2` comes before the update in `po ∪ rf`, so every run accepted in order logs it first:
the update then needs a key below its key. -/
example : Relation.TransGen lbUpd.porfStep ⟨1, 0⟩ ⟨0, 1⟩ :=
  .tail (b := ⟨0, 0⟩)
    (.tail (b := ⟨1, 1⟩) (.single (.inl
        (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))) (.inr (by decide)))
    (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))

/-- The update's only sourceless read returns `0`. -/
theorem lbUpd_initVal : lbUpd.InitVal fun _ => 0 := by
  intro r x v hrf _ hv
  have hall : ∀ e ∈ lbUpd.events, lbUpd.rf e = none → ((lbUpd.lab e).bind Lab.rval? = none ∨
      (lbUpd.lab e).bind Lab.rval? = some 0) := by decide
  cases hl : lbUpd.lab r with
  | none => rw [hl] at hv; cases hv
  | some l =>
    rcases hall r ((mem_events r).mpr (mem_of_lab hl)) hrf with h | h <;> rw [h] at hv
    · cases hv
    · exact (Option.some.inj hv).symm

theorem lbUpd_wf : lbUpd.Wf := wfB_iff.mp (by decide +kernel)

/-- **SC rejects it**: the update reads before `x := 2`, which comes before it in `po ∪ rf`. -/
example : ¬ (SC.cat : Cat Mo Nat Nat Empty).cons .anyValue lbUpd := fun h => by
  have hc := (consB_iff rfl lbUpd_wf (coOf_iff (rfL := [(⟨0, 0⟩, ⟨1, 1⟩)]))
    (fun e he => (mem_events e).mpr he) (by decide +kernel)).mpr h
  exact absurd hc (by decide +kernel)

/-! ## Keys -/

/-- A key strictly between two rational keys. -/
example : ∃ c : Rat, 1 < c ∧ c < 2 := DenseKeys.between 1 2 (by decide)

/-- A key below `0`. -/
example : ∃ c : Rat, c < 0 := DenseKeys.below 0

/-- A key above every key used. -/
example : ∃ c : Rat, ∀ k ∈ [1, 5, 2], k < c := exists_key_above_all _

/-- `Nat` has no key between `0` and `1`, nor below `0`. -/
example : ¬ ∃ c : Nat, 0 < c ∧ c < 1 := by omega
example : ¬ DenseKeys Nat := nat_not_denseKeys

end FVM.Tests.Concurrency.Model.Extension.Update
