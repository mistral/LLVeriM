import FVM.Core.Trace.Partial
import FVM.Core.Trace.Fuel
import FVM.Core.Logic.Floyd
import FVM.Tests.Core.Logic.Support
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Trace.Partial`

Loops over `T`, proved by the measure-free Floyd rule `iter_partial`, its side condition discharged
by the lemmas of `FVM.Core.Trace.Partial` (`divOK_partial`, `divOK_always`):
* `PartialWP (T E)` is found by instance search, with its side condition;
* partial correctness of the Collatz loop, which emits every value it passes before reaching `1`:
  no measure is known for it, and none is needed. By `iter_partial` with `divOK_partial`, and by
  `vcgen` (`Spec.iter_partial`), which emits the side condition as one of three VCs;
* an event predicate on every event: every event of the Collatz loop is at least `2`, by
  `iter_partial` with `divOK_always`, from any history that meets the predicate; and the same for a
  server that never returns, whose events, read off the `wp`, are all at least `2`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Trace.Partial

open FVM FVM.Tests.Core.Logic

example : PartialWP (T Nat) (List Nat → Prop) (DivPost Nat)
    (fun P D => ∀ h, P h → admissible (fun s => D (Str.prepend h s))) :=
  inferInstance

/-! ## Partial correctness -/

/-- One step of the Collatz loop: return at `n ≤ 1`, otherwise emit `n` and go on. -/
def collatz (n : Nat) : T Nat (Nat ⊕ Nat) :=
  if n ≤ 1 then pure (.inr n) else T.ret [n] (.inl (if n % 2 = 0 then n / 2 else 3 * n + 1))

#guard (iterFuel collatz 9 6).toOption == some ([6, 3, 10, 5, 16, 8, 4, 2], 1)
#guard (iterFuel collatz 8 6).toOption == none
#guard (iterFuel collatz 1 1).toOption == some ([], 1)

/-- **Partial correctness by the Floyd rule**: from `n ≥ 1`, if the loop returns, it returns `1`. -/
theorem collatz_partial (n : Nat) :
    Triple (iter collatz n) (fun _ => 1 ≤ n) (fun r _ => r = 1) DivPost.partial :=
  iter_partial (fun s _ => 1 ≤ s) (fun _ h _ => divOK_partial h)
    (fun n => ⟨fun h hn => by
      unfold collatz
      split
      · simp; omega
      · simp only [T.wp_ret]; split <;> omega⟩) n

/-- The same by `vcgen`: three VCs, the side condition (closed by `divOK_partial`), the exit and
the back edge; `vcgen` closes the entry VC itself. -/
example (n : Nat) :
    ⦃ fun _ : List Nat => 1 ≤ n ⦄ iter collatz n ⦃ fun r _ => r = 1; DivPost.partial ⦄ := by
  vcgen [collatz] invariants
  | inv1 => fun s _ => 1 ≤ s
  vcs_eq 3
  all_goals first
    | exact fun h _ => divOK_partial h
    | grind

/-! ## An event predicate on every event -/

/-- Every event is at least `2`. -/
abbrev G : Nat → Nat → Prop := fun _ e => 2 ≤ e

/-- **An event predicate on every event, by the Floyd rule**: from a history that meets `G`, every
event the loop emits is at least `2`, whether it returns or diverges. -/
theorem collatz_safe (n : Nat) :
    Triple (iter collatz n) (fun h => SafeHist G h ∧ 1 ≤ n) (T.safePost G fun r _ => r = 1)
      (DivPost.always G) :=
  iter_partial (fun s h => SafeHist G h ∧ 1 ≤ s) (fun _ h hI => divOK_always G h hI.1)
    (fun n => ⟨fun h ⟨hh, hn⟩ => by
      unfold collatz
      split
      · simp only [T.pure_eq, T.wp_ret, List.append_nil, T.safePost_apply]
        exact ⟨hh, by omega⟩
      · simp only [T.wp_ret, SafeHist.append_singleton]
        exact ⟨⟨hh, by omega⟩, by split <;> omega⟩⟩) n

/-- A server that emits `2` forever. -/
def server (n : Nat) : T Nat (Nat ⊕ Empty) := T.ret [2] (.inl (n + 1))

theorem server_safe :
    Triple (iter server 0) (SafeHist G) (T.safePost G fun _ _ => True) (DivPost.always G) :=
  iter_partial (fun _ h => SafeHist G h) (fun _ h hh => divOK_always G h hh)
    (fun _ => ⟨fun h hh => by simp [server, hh]⟩) 0

/-- Read off the `wp` from the empty history: the server's trace, infinite, has only events that
are at least `2`. -/
example : ∀ n e, (iter server 0).events n = some e → 2 ≤ e := by
  have hw := server_safe.le_wp [] SafeHist.nil
  rw [T.wp_eq] at hw
  cases hr : iter server 0 with
  | ret _ a => exact a.elim
  | div s => rw [hr] at hw; simpa [DivPost.always] using hw

end FVM.Tests.Core.Trace.Partial
