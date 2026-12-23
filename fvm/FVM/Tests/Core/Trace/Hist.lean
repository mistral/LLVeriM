import FVM.Core.Trace.Hist

/-!
# Tests for `FVM.Core.Trace.Hist`

Histories that meet an event predicate (`SafeHist`) are checked event by event, indices included,
and `InfOften` and `EvAlways` on predicates of indices.
-/

namespace FVM.Tests.Core.Trace.Hist

open FVM

/-- Two events. -/
inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

/-! ## Histories that meet an event predicate -/

/-- Only `tick` is allowed, at every index. -/
def OnlyTicks (_ : Nat) (e : Ev) : Prop := e = .tick

example : SafeHist OnlyTicks [.tick, .tick] := by simp [OnlyTicks]

example : ¬ SafeHist OnlyTicks [.tick, .puts] := by simp [OnlyTicks]

/-- The event predicate sees indices: the event at index `n` must be `n`, on a literal history and
on one built by appending. -/
example : SafeHist (fun n (e : Nat) => e = n) [0, 1, 2] := by simp

example : SafeHist (fun n (e : Nat) => e = n) ([0, 1] ++ [2]) := by
  rw [SafeHist.append_singleton]; simp

/-! ## Infinitely often, eventually always -/

/-- The even indices come infinitely often, but not from some index on. -/
example : InfOften (fun m => m % 2 = 0) := fun n => ⟨2 * n, by omega, by omega⟩

example : ¬ EvAlways (fun m => m % 2 = 0) := fun ⟨n, hn⟩ => by
  have := hn (2 * n + 1) (by omega); omega

/-- The indices greater than `3` are there from some index on, hence infinitely often. -/
example : InfOften (fun m => 3 < m) := EvAlways.infOften ⟨4, fun _ h => by omega⟩

/-- An index less than `3` does not come infinitely often: from some index on, there is none. -/
example : EvAlways (fun m => ¬ m < 3) :=
  not_infOften.mp fun h => by obtain ⟨m, hm, hlt⟩ := h 3; omega

end FVM.Tests.Core.Trace.Hist
