import FVM.Libraries.Concurrency.Graph.NoLeave

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.NoLeave`

Two threads share barrier `0`; each ends with an unsynchronised drop from it, the drop a language
may log at a thread's end.

* `ends`: both meet at phase `0`, thread `1` reads what thread `0` wrote before the phase, and
  both end after it, their drops logged at phase `1`. The drops are labels that order only causally
  (`ends_causal`), so `Graph.cau_eq_empty_of` does not apply; no event leaves phase `1`, so the
  graph meets `Graph.NoLeave` and has no causal edge (`ends_no_cau`).
* `earlyEnd`: thread `0` writes and ends during phase `0`, which thread `1` then leaves before
  reading: a causal edge from the drop to the leave (`earlyEnd_cau`), so the graph does not meet
  `Graph.NoLeave` (`earlyEnd_not_noLeave`).
-/

namespace FVM.Tests.Concurrency.Graph.NoLeave

open FVM.Concurrency Graph

/-- labels with one mode, locations and values in `Nat`, no observable payload -/
abbrev L := Lab Unit Nat Nat Empty

/-- **Both threads end after the phase they meet at.** Thread `0` writes `x := 1`, arrives at and
leaves phase `0` of barrier `0`, and ends; thread `1` arrives and leaves, reads `x`, and ends. Each
end is a drop logged at phase `1`. -/
def ends : Graph Unit Nat Nat Empty :=
  ⟨[[.wr () 0 1, .arrive 0 0, .leave 0 0 (some 0), .drop 0 1 .unsync],
    [.arrive 0 0, .leave 0 0 (some 0), .rd () 0 1, .drop 0 1 .unsync]],
    fun e => if e = ⟨1, 2⟩ then some ⟨0, 0⟩ else none, fun _ _ => False⟩

/-- **`cau_eq_empty_of` does not apply**: thread `0`'s end orders only causally. -/
theorem ends_causal : ends.has Lab.isCausal ⟨0, 3⟩ := ⟨_, rfl, rfl⟩

/-- the labels of `ends`, position by position -/
theorem ends_lab (e : Eid) (l : L) (h : ends.lab e = some l) :
    l ∈ [.wr () 0 1, .arrive 0 0, .leave 0 0 (some 0), .drop 0 1 .unsync, .rd () 0 1] := by
  rcases e with ⟨t, i⟩
  rcases t with _ | _ | t <;> rcases i with _ | _ | _ | _ | i <;>
    simp [ends, Graph.lab] at h <;> subst h <;> simp

/-- **`ends` meets `NoLeave`**: its labels allow no unsynchronised spawn, no detach, and its
drops are logged at phase `1`, which no event leaves, nor a later one. -/
theorem ends_noLeave : ends.NoLeave :=
  NoLeave.of_labs (S := fun l => l ∈ ([.wr () 0 1, .arrive 0 0, .leave 0 0 (some 0),
    .drop 0 1 .unsync, .rd () 0 1] : List L))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all <;> omega) ends_lab

/-- **and so has no causal edge**, though its ends are causal labels. -/
theorem ends_no_cau : ∀ a b, ¬ ends.cau a b := cau_empty_of_noLeave ends_noLeave

/-- **A thread that ends before the other leaves the phase.** Thread `0` writes `x := 1` and
ends during phase `0` (a drop logged at phase `0`); thread `1` arrives at and leaves phase `0`,
then reads `x`. -/
def earlyEnd : Graph Unit Nat Nat Empty :=
  ⟨[[.wr () 0 1, .drop 0 0 .unsync], [.arrive 0 0, .leave 0 0 (some 0), .rd () 0 1]],
    fun e => if e = ⟨1, 2⟩ then some ⟨0, 0⟩ else none, fun _ _ => False⟩

/-- **A causal edge** from thread `0`'s end to thread `1`'s leave of the phase it ended in. -/
theorem earlyEnd_cau : earlyEnd.cau ⟨0, 1⟩ ⟨1, 1⟩ := by decide

/-- **so `earlyEnd` does not meet `NoLeave`.** -/
theorem earlyEnd_not_noLeave : ¬ earlyEnd.NoLeave :=
  fun h => cau_empty_of_noLeave h _ _ earlyEnd_cau

end FVM.Tests.Concurrency.Graph.NoLeave
