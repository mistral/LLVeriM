import FVM.Libraries.Concurrency.Graph.Ext

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Ext`

Appending to thread `2` of a one-thread graph creates thread `1` empty; the new event is `⟨2, 0⟩`
and reads from the source given. A write appended to thread `0` is coherence-after the earlier
write to its location.
-/

namespace FVM.Tests.Concurrency.Graph.Ext

open FVM.Concurrency Graph

/-- One thread, one write of `x := 1`. -/
def G : Graph Unit Nat Nat Empty := ⟨[[.wr () 0 1]], fun _ => none, fun _ _ => False⟩

example : (G.snoc 2 (.rd () 0 1) (some ⟨0, 0⟩)).thr = [[.wr () 0 1], [], [.rd () 0 1]] := by
  decide

example : G.next 2 = ⟨2, 0⟩ := rfl

example : (G.snoc 2 (.rd () 0 1) (some ⟨0, 0⟩)).rf ⟨2, 0⟩ = some ⟨0, 0⟩ := rf_snoc_next

example : (G.snoc 2 (.rd () 0 1) (some ⟨0, 0⟩)).lab ⟨2, 0⟩ = some (.rd () 0 1) := lab_snoc_next

/-- The old write keeps its label and has no source. -/
example : (G.snoc 2 (.rd () 0 1) (some ⟨0, 0⟩)).rf ⟨0, 0⟩ = none := by
  rw [rf_snoc_ne (by decide)]; rfl

/-- **A write appended to thread `0` is coherence-after the earlier write to `x`.** -/
example : (G.snoc 0 (.wr () 0 2) none).co ⟨0, 0⟩ ⟨0, 1⟩ :=
  .inr ⟨rfl, rfl, (has_iff _ _).mpr rfl, rfl⟩

end FVM.Tests.Concurrency.Graph.Ext
