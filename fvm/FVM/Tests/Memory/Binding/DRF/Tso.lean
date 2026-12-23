import FVM.Libraries.Memory.Binding.DRF.Tso
import FVM.Tests.Memory.Binding.DRF.Rvwmo

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Tso`: DRF-SC for TSO through the prefix route

The modes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`. The tests use plain accesses only, whose
classification no choice of annotations changes.

* **The laws** at these modes (`Tso.prefixLaws`).
* **The program RVWMO's lift cannot reach** (`lbcProg` of `FVM.Tests.Memory.Binding.DRF.Rvwmo`):
  `x = 0; r = x; if r = 1 then y = 1 ‖ y = 0; r = y; if r = 1 then x = 1`, every read receptive.
  Its SC graphs are race-free under RVWMO's measure (`lb_scRaceFree`). Under RVWMO its
  load-buffering graph is racy and not SC, so it has no race witness. TSO rejects that graph
  (`lbcG_not_tso`), and DRF-SC for TSO (`Tso.drf_sc`) makes every graph of the program that TSO
  accepts with acyclic program order race-free and SC (`lbc_tso`). The graph where both reads
  return `0` is one (`lbc0G`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (holds_of_check not_holds_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Tso

open FVM.Concurrency Graph RE FVM.Tests.Memory.WeakModels.Rvwmo FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF.Rvwmo

/-- TSO at these labels -/
abbrev tso : Cat RvMd Nat Nat Empty := FVM.Memory.WeakModels.Tso.cat

/-- **TSO meets the prefix route's laws** at these modes. -/
example : PrefixLaws (fun G : Graph RvMd Nat Nat Empty => Acyclic G.po ∧ tso.cons .forbidden G ∧
    G.TsoModes) RaceRule.rvwmo .forbidden (fun l => (l.isMem && l.md ModeClass.acq) = false) :=
  FVM.Memory.Binding.Tso.prefixLaws .forbidden

/-- **TSO rejects the load-buffering graph of `lbcProg`**, which RVWMO accepts (`lbcG_rv`). -/
theorem lbcG_not_tso : ¬ tso.cons .forbidden lbcG := fun h =>
  not_holds_of_check (ax := .acyclic FVM.Memory.WeakModels.Tso.main) (by decide +kernel)
    (by decide +kernel) (h.2.2 _ (by simp [tso, FVM.Memory.WeakModels.Tso.cat]))

/-- The graphs of `lbcProg` are in TSO's fragment: their accesses are plain. -/
theorem lbc_tsoModes {G : Graph RvMd Nat Nat Empty} (hP : lbcProg.runs G.lab) : G.TsoModes := by
  intro e l hl _
  have h := hP _ _ hl
  obtain ⟨t, _ | _ | _ | i⟩ := e
  · obtain ⟨-, rfl⟩ := h; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · obtain ⟨-, v, rfl⟩ := h; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · obtain ⟨-, rfl, -⟩ := h; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact h.elim

/-- **DRF-SC for TSO applies to `lbcProg`**: every graph of it that TSO accepts with acyclic
program order is race-free under RVWMO's measure and SC. -/
theorem lbc_tso {G : Graph RvMd Nat Nat Empty} (hP : lbcProg.runs G.lab) (hG : G.Wf)
    (hpo : Acyclic G.po) (hc : tso.cons .forbidden G) :
    G.RaceFreeR RaceRule.rvwmo ∧ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden G :=
  FVM.Memory.Binding.Tso.drf_sc lbcProg (fun _ hR _ => hR) (lb_scRaceFree pl) hP hG hpo hc
    (lbc_tsoModes hP)

/-! ## A graph the theorem covers -/

def lbc0Thr : RThr := [[.wr pl 0 0, .rd pl 0 0], [.wr pl 1 0, .rd pl 1 0]]
def lbc0Rf : List (Eid × Eid) := [(⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨1, 0⟩)]
/-- `lbcProg`'s graph where both reads return `0`, from their own thread's write -/
abbrev lbc0G : Graph RvMd Nat Nat Empty := mkG lbc0Thr lbc0Rf []

theorem lbc0G_wf : lbc0G.Wf := wfB_iff.mp (by decide +kernel)

theorem lbc0G_tso : tso.cons .forbidden lbc0G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem lbc0G_po : Acyclic lbc0G.po := by
  have h : (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds lbc0G :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

theorem lbc0G_runs : lbcProg.runs lbc0G.lab := by
  rintro ⟨t, i⟩ l h
  rcases t with _ | _ | t <;> rcases i with _ | _ | i <;>
    simp [mkG, Graph.lab, lbc0Thr] at h <;> subst h <;> simp [lbOk]

/-- **`lbc0G` is race-free and SC**, by DRF-SC for TSO. -/
example :
    lbc0G.RaceFreeR RaceRule.rvwmo ∧ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden lbc0G :=
  lbc_tso lbc0G_runs lbc0G_wf lbc0G_po lbc0G_tso

end FVM.Tests.Memory.Binding.DRF.Tso
