import FVM.Libraries.Memory.Binding.DRF.Stamped.Accept
import FVM.Tests.Memory.Binding.DRF.Stamped.Graph

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Stamped.Accept`: the growing memory's run

The growing memory (`grow`) on its graph (`GG`) under the rule `rHb` of
`FVM.Tests.Memory.Binding.DRF.Stamped.Graph`, ranked as its time stamps (`τ`: thread `0`'s events
first, then the grow, then the check and the read of the byte). The test also exercises
`FVM.Libraries.Memory.Binding.DRF.Stamped.Interleave`.

* The rank orders the graph as the time stamps do (`grow_rank`).
* **The interleaving's graph is SC-consistent** (`interleave_sc'`), and in it the check reads the
  grown length, `2` (`interleave_check`), where the execution's check reads `1`.
* **The run is accepted** under the rule over SC with any value for racing reads
  (`run_accepted'`): its check, racing in the execution, names no source (`run_check`), and its read
  of the byte takes the initial byte (`run_byte`).
-/

open FVM.Memory.Binding FVM.Concurrency Graph

namespace FVM.Tests.Memory.Binding.DRF.Stamped.Accept

open FVM.Tests.Memory.Binding.DRF.Stamped (grow grow_valid grow_racy)
open FVM.Tests.Memory.Binding.DRF.Stamped.Graph (ev GG rHb grow_onGraph hb_iff)

/-- **The rank**: thread `0`'s two events, then the grow, then thread `2`'s two reads. -/
def τ (e : Eid) : Nat := (if e.tid = 0 then 0 else if e.tid = 1 then 2 else 3) + e.idx

theorem po_rank : ∀ a b, GG.po a b → τ a < τ b := by
  have step : ∀ a ∈ GG.events, ∀ b ∈ GG.events,
      ((GG.lab a).bind fun la => (GG.lab b).map fun lb => RE.poStepB a la b lb) = some true →
        τ a < τ b := by decide
  have hstep : ∀ a b, GG.poStep a b → τ a < τ b := by
    rintro a b ⟨la, lb, ha, hb, he⟩
    refine step a ((GG.mem_events a).2 (GG.mem_of_lab ha)) b
      ((GG.mem_events b).2 (GG.mem_of_lab hb)) ?_
    simp [ha, hb, RE.poStepB_iff.mpr he]
  intro a b h
  induction h with
  | single h => exact hstep _ _ h
  | tail _ h ih => exact Nat.lt_trans ih (hstep _ _ h)

set_option synthInstance.maxSize 1024 in
theorem grow_rank : grow.Rank ev GG τ where
  inj := by
    have key : ∀ a ∈ GG.events, ∀ b ∈ GG.events, τ a = τ b → a = b := by decide
    exact fun a b ha hb => key a ((GG.mem_events a).2 ha) b ((GG.mem_events b).2 hb)
  tot := by simp only [StampedExec.Acc]; decide
  po := po_rank
  cau a b h := absurd h (GG.not_cau_of_check (by decide) a b)

/-- **The interleaving's graph is SC-consistent.** -/
theorem interleave_sc' :
    (GG.interleave τ).Wf ∧ (SC.cat : Cat Unit (Fin 2) Nat Empty).cons .anyValue (GG.interleave τ) :=
  interleave_sc grow_rank.inj grow_rank.po grow_rank.cau (.inl rfl)

/-- **In the interleaving the check reads the grown length**: the grow is its latest write. -/
theorem interleave_check : (GG.interleave τ).lab ⟨2, 0⟩ = some (.rd () 0 2) := by
  have hl : grow.Latest 0 3 2 := by simp only [StampedExec.Latest]; decide
  have hw := latestW_eq grow_rank.inj (grow_onGraph.isLatest grow_rank (.inl (by decide))
    (by decide) hl)
  have hv : GG.latestVal τ ⟨2, 0⟩ = some 2 := by
    simp only [latestVal]
    rw [show (⟨2, 0⟩ : Eid) = ev 3 0 from rfl, hw]
    rfl
  rw [interleave_lab, hv]
  rfl

set_option synthInstance.maxSize 1024 in
/-- **The run is accepted** under the rule over SC with any value for racing reads. -/
theorem run_accepted' :
    (GG.latestAt τ (GG.runSrc τ rHb)).Wf ∧ (GG.latestAt τ (GG.runSrc τ rHb)).RaceRuleOk rHb
      (fun _ _ _ => True) ((SC.cat : Cat Unit (Fin 2) Nat Empty).cons .anyValue) :=
  grow_onGraph.run_accepted grow_rank grow_valid (by decide) (by decide)
    (fun _ _ _ _ _ _ _ h => h) (fun a b x ha hb h => (hb_iff a b x ha hb).1 h)
    (fun _ _ _ _ _ _ => trivial) (.inl rfl)

set_option synthInstance.maxSize 1024 in
/-- **The check names no source**: it races in the execution, so the run's sourced reads leave it
out. -/
theorem run_check : (GG.latestAt τ (GG.runSrc τ rHb)).rf (ev 3 0) = none := by
  have hn : ¬ GG.runSrc τ rHb (ev 3 0) := fun hs => by
    obtain ⟨e, x, he, hr, hnr⟩ :=
      grow_onGraph.runSrc_notRacy (fun a b x ha hb h => (hb_iff a b x ha hb).1 h) hs
    have key : ∀ (e : Fin 5) (x : Fin 2), ev e x = ev 3 0 → grow.rd e x → e = 3 ∧ x = 0 := by
      decide
    obtain ⟨rfl, rfl⟩ := key e x he hr
    exact hnr grow_racy
  simp only [Graph.latestAt, hn, ite_false]

set_option synthInstance.maxSize 1024 in
/-- **The read of the byte takes the initial byte**: it races with nothing. -/
theorem run_byte : (GG.latestAt τ (GG.runSrc τ rHb)).rf (ev 4 1) = some (ev 1 1) := by
  have hnr : ¬ grow.Racy 1 4 := by
    simp only [StampedExec.Racy, StampedExec.MaySee, StampedExec.DataRace, StampedExec.Acc]
    decide
  have hs : GG.runSrc τ rHb (ev 4 1) := by
    refine runSrc_of (fun _ _ _ _ _ _ _ h => h) ((grow_onGraph.rd 4 1 (.inl (by decide))).1
      (by decide)) fun h => hnr ?_
    exact (grow_onGraph.latestAt _).racy (fun a b x ha hb h => (hb_iff a b x ha hb).2 h)
      (.inl (by decide)) h
  simp only [Graph.latestAt, hs, ite_true]
  exact grow_onGraph.latestW_ev grow_rank grow_valid (by decide) hnr (by decide)

end FVM.Tests.Memory.Binding.DRF.Stamped.Accept
