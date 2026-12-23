import FVM.Libraries.Concurrency.Model.Init

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Init`

A sourceless read of `x` that returns `0` satisfies `InitVal (fun _ => 0)`; one that returns `1`
does not, so SC over memories that start at `0` rejects it while SC with any value for sourceless
reads accepts it. SC with initial values is truncation-exact.
-/

namespace FVM.Tests.Concurrency.Model.Init

open FVM.Concurrency Graph

/-- One thread reading `x` with value `v` and no source. -/
def R (v : Nat) : Graph Unit Nat Nat Empty := ⟨[[.rd () 0 v]], fun _ => none, fun _ _ => False⟩

theorem lab_R (v : Nat) (e : Eid) (l : Lab Unit Nat Nat Empty) (h : (R v).lab e = some l) :
    e = ⟨0, 0⟩ ∧ l = .rd () 0 v := by
  obtain ⟨t, i⟩ := e
  match t, i with
  | 0, 0 => simp [R, Graph.lab] at h; exact ⟨rfl, h.symm⟩
  | 0, i + 1 => simp [R, Graph.lab] at h
  | t + 1, _ => simp [R, Graph.lab] at h

example : (R 0).InitVal (fun _ => 0) := by
  intro r x v _ _ hv
  cases hl : (R 0).lab r with
  | none => rw [hl] at hv; cases hv
  | some l =>
    obtain ⟨-, rfl⟩ := lab_R 0 r l hl
    rw [hl] at hv; simp [Lab.rval?] at hv; exact hv.symm

example : ¬ (R 1).InitVal (fun _ => 0) := fun h => absurd (h ⟨0, 0⟩ 0 1 rfl rfl rfl) (by decide)

example : (SC.splitInit (fun _ => (0 : Nat)) : SplitModel Unit Nat Nat Empty).TruncExact :=
  SC.truncExact_init _

end FVM.Tests.Concurrency.Model.Init
