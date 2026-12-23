import FVM.Core.Trace.StepActivation
import FVM.Core.Trace.Hist

/-!
# Tests for `FVM.Core.Trace.StepActivation` on toy step functions

The generic theory, with no LLVM:

* the silent-cycle detector on small examples: it finds the cycles of `stuck` and `tri`, a hit is a
  kernel-checked violation (`stuck_viol`), and it says nothing on `climb`, a silent divergence that
  never repeats a state;
* **blame under a suspended activation**: `f` (`mustprogress`, depth 1)
  calls `g` (`mustprogress`, depth 2), which emits one event and calls `h` (not `mustprogress`,
  depth 3), which spins. After the event `f`'s activation runs silently forever and the literal
  carve-out does not cover it (its direct callee `g` owes progress), so `f` is in violation
  (`event_viol`), as without the event (`silent_viol`). Blame does not start only at states
  where `f` is running, which would let the event excuse it;
* **`willreturn`**: an activation that emits forever has no `mustprogress` violation but violates
  `willreturn` (`emit_wr`, `emit_noMP`); one whose run ends with a bad result while it is live
  violates it (`exit_wr`); a countdown comes back (`down_returns`), so it has no violation and no
  silent hang (`down_noWR`, `down_noSilent`).
-/

namespace LLVM2Lean.Tests.IR.Progress.Generic

open LLVM2Lean FVM FVM.TStep

/-! ## The detector -/

/-- `while (x ≠ 0) {}` with `x` constant: the state `(label, x)` silently returns to itself. -/
def stuck : TStep Unit (Nat × Nat) Nat := fun (l, x) =>
  if x ≠ 0 then ([], .inl (l, x)) else ([], .inr 7)

/-- A three-state silent cycle. -/
def tri : TStep Unit Nat Nat := fun l => ([], .inl ((l + 1) % 3))

/-- `while (1) i++` on unbounded `Nat`: silent forever, never the same state. -/
def climb : TStep Unit Nat Nat := fun i => ([], .inl (i + 1))

#guard TStep.detect stuck (fun _ => 1) (fun _ _ => true) (0, 5) 10 == some (0, 1)
#guard TStep.detect stuck (fun _ => 1) (fun _ _ => true) (0, 0) 10 == none
#guard (TStep.detect tri (fun _ => 1) (fun _ _ => true) 0 10).isSome
#guard TStep.detect climb (fun _ => 1) (fun _ _ => true) 0 1000 == none
-- The activation at the cycle's depth must owe progress.
#guard TStep.detect stuck (fun _ => 1) (fun k _ => k == 2) (0, 5) 10 == none

/-- **A detector hit is a kernel-checked violation.** -/
theorem stuck_viol :
    TStep.ActSilentDiv stuck (fun _ => 1) (fun _ _ => true = true) (fun _ _ => False) .direct (0, 5) :=
  TStep.detect_sound (st := stuck) (dep := fun _ => 1) (owes := fun _ _ => true)
    (exempt := fun _ _ => False) (x := (0, 5)) (fuel := 10) (w := (0, 1)) (.refl _) (by decide)

/-- The frame-blind consequence, by `silentForever_of_cycle`. -/
theorem tri_silent : TStep.SilentForever tri 0 :=
  TStep.silentForever_of_cycle (dep := fun _ => 0) (n := 3) (by decide) (by decide)

/-! ## Blame under a suspended activation -/

/-- `0`: `f` runs; `1`: the call of `g`; `2`: `g` runs and emits `ev` events; `3`: `g` calls `h`;
`4`: the call of `h`; `5`: `h` spins. -/
def chainStep (ev : Bool) : TStep Unit Nat Unit := fun n =>
  match n with
  | 0 => ([], .inl 1)
  | 1 => ([], .inl 2)
  | 2 => (if ev then [()] else [], .inl 3)
  | 3 => ([], .inl 4)
  | 4 => ([], .inl 5)
  | 5 => ([], .inl 5)
  | _ => ([], .inr ())

/-- The depths: a call state counts its callee. -/
def chainDep : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3 | _ => 0

/-- `f` (depth 1) and `g` (depth 2) owe progress, `h` (depth 3) excuses its caller. -/
def chainOwes (k : Nat) (_ : Nat) : Prop := k = 1 ∨ k = 2
def chainNonMP (k : Nat) (_ : Nat) : Prop := k = 3

theorem chain_le {ev : Bool} {x y : Nat} {t : List Unit} (h : Star (chainStep ev) x t y)
    (hx : x ≤ 5) : y ≤ 5 := by
  induction h with
  | refl => exact hx
  | next s s' s'' es t hs _ ih =>
    apply ih
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chainStep] at hs <;> omega

/-- From state `3` on, `f`'s activation is silent forever above depth 1. -/
theorem chain_silent (ev : Bool) : SilentAbove (chainStep ev) chainDep 1 3 :=
  SilentAbove.coinduct (chainStep ev) chainDep 1 (fun n => n = 3 ∨ n = 4 ∨ n = 5) (fun x h => by
    rcases h with rfl | rfl | rfl
    · exact ⟨4, rfl, by decide, .inr (.inl rfl)⟩
    · exact ⟨5, rfl, by decide, .inr (.inr rfl)⟩
    · exact ⟨5, rfl, by decide, .inr (.inr rfl)⟩) 3 (.inl rfl)

/-- Nothing excuses `f` under the literal reading: its direct callee `g` owes progress. -/
theorem chain_not_blocked (ev : Bool) (x : Nat) :
    ¬ Excused (chainStep ev) chainDep chainNonMP .direct 1 x := by
  rintro ⟨t, y, d, -, hd, -, hn, -⟩
  simp only [Excuse.covers_direct, chainNonMP] at hd hn
  omega

/-- The run reaches state `3`, with the event if `ev`. -/
theorem chain_reach (ev : Bool) : Star (chainStep ev) 0 (if ev then [()] else []) 3 := by
  cases ev
  · exact .next 0 1 3 [] [] rfl (.next 1 2 3 [] [] rfl (.next 2 3 3 [] [] rfl (.refl 3)))
  · exact .next 0 1 3 [] [()] rfl (.next 1 2 3 [] [()] rfl (.next 2 3 3 [()] [] rfl (.refl 3)))

/-- **With an event in `g` before the hang, `f` is still blamed**, from the state after the
event, where it is suspended. -/
theorem event_viol : ActSilentDivAt (chainStep true) chainDep chainOwes chainNonMP .direct 1 0 :=
  ⟨_, 3, chain_reach true, by decide, .inl rfl, chain_silent true, chain_not_blocked true 3⟩

/-- ... as without the event. -/
theorem silent_viol : ActSilentDiv (chainStep false) chainDep chainOwes chainNonMP .direct 0 :=
  ⟨1, _, 3, chain_reach false, by decide, .inl rfl, chain_silent false, chain_not_blocked false 3⟩

/-- `g` is excused, with or without the event: its direct callee `h` never returns. -/
theorem g_blocked (ev : Bool) {x : Nat} (hx : 1 ≤ x) (h5 : x ≤ 5) :
    Excused (chainStep ev) chainDep chainNonMP .direct 2 x := by
  have h5' : DivAbove (chainStep ev) chainDep 3 5 :=
    DivAbove.coinduct (chainStep ev) chainDep 3 (· = 5) (fun x h => by
      subst h; exact ⟨5, [], rfl, by decide, rfl⟩) 5 rfl
  have : ∃ t, Star (chainStep ev) x t 5 := by
    rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, .next 1 2 5 [] _ rfl (.next 2 3 5 _ _ rfl (.next 3 4 5 [] _ rfl
        (.next 4 5 5 [] [] rfl (.refl 5))))⟩
    · exact ⟨_, .next 2 3 5 _ _ rfl (.next 3 4 5 [] _ rfl (.next 4 5 5 [] [] rfl (.refl 5)))⟩
    · exact ⟨_, .next 3 4 5 [] _ rfl (.next 4 5 5 [] [] rfl (.refl 5))⟩
    · exact ⟨_, .next 4 5 5 [] [] rfl (.refl 5)⟩
    · exact ⟨_, .refl 5⟩
  obtain ⟨t, hs⟩ := this
  exact ⟨t, 5, 3, hs, rfl, by decide, rfl, h5'⟩

/-- **Exactly `f` is to blame**, with the event. -/
theorem event_blame (k : Nat) :
    ActSilentDivAt (chainStep true) chainDep chainOwes chainNonMP .direct k 0 ↔ k = 1 := by
  refine ⟨?_, fun h => h ▸ event_viol⟩
  rintro ⟨t, x, hs, hd, hk | hk, -, hb⟩
  · exact hk
  · subst hk
    have h5 := chain_le hs (by decide)
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact absurd hd (by decide)
    · exact absurd (g_blocked true hx h5) hb

/-! ## `willreturn` -/

/-- An activation at depth 1 that emits forever. -/
def emit : TStep Unit Nat Bool := fun n => ([()], .inl n)

/-- **It violates `willreturn`**: it never goes below its depth. -/
theorem emit_wr : TStep.ActNoReturn emit (fun _ => 1) (fun k _ => k = 1) (· = true) 0 :=
  ⟨1, [], 0, .refl 0, by decide, rfl, .inl (DivAbove.coinduct emit (fun _ => 1) 1 (fun _ => True)
    (fun x _ => ⟨x, [()], rfl, by decide, trivial⟩) 0 trivial)⟩

/-- **... but not `mustprogress`**: it is never silent. -/
theorem emit_noMP (rd : Excuse) :
    ¬ ActSilentDiv emit (fun _ => 1) (fun k _ => k = 1) (fun _ _ => False) rd 0 := by
  rintro ⟨k, t, x, -, -, -, hsil, -⟩
  obtain ⟨x', hs, -⟩ := hsil.step
  cases hs

/-- An activation at depth 1 whose run ends at once with result `true` (an exit). -/
def exitStep : TStep Unit Nat Bool := fun _ => ([], .inr true)

/-- **Ending the run while live violates `willreturn`** when the end is `bad`. -/
theorem exit_wr : TStep.ActNoReturn exitStep (fun _ => 1) (fun k _ => k = 1) (· = true) 0 :=
  ⟨1, [], 0, .refl 0, by decide, rfl, .inr ⟨[], 0, [], true, .refl 0, rfl, rfl⟩⟩

/-- ... and not when it is a normal end. -/
theorem exit_ok : ¬ TStep.ActNoReturn exitStep (fun _ => 1) (fun k _ => k = 1) (· = false) 0 :=
  TStep.not_actNoReturn_of_halts (.ret 0 [] true rfl) (by decide)

/-- A countdown at depth 1; at `0` it has returned (depth 0) and the run ends. -/
def down : TStep Unit Nat Unit := fun n =>
  match n with
  | 0 => ([], .inr ())
  | n + 1 => ([], .inl n)

def downDep (n : Nat) : Nat := if n = 0 then 0 else 1

/-- **The countdown comes back** (the constructive contract). -/
theorem down_returns : ∀ n, Returns down downDep (fun _ => False) 1 (n + 1)
  | 0 => .pop 1 0 [] rfl (by decide)
  | n + 1 => .next (n + 2) (n + 1) [] rfl (by simp [downDep]) (down_returns n)

/-- So no `willreturn` violation ... -/
theorem down_noWR (n : Nat) :
    ¬ NoReturn down downDep (fun _ => False) 1 (n + 1) :=
  returns_iff.mp (down_returns n)

/-- ... and no silent hang inside it (`willreturn` implies progress). -/
theorem down_noSilent (n : Nat) : ¬ SilentAbove down downDep 1 (n + 1) :=
  Returns.not_silentAbove_of_starAbove (down_returns n) [] (n + 1) (.refl _)

end LLVM2Lean.Tests.IR.Progress.Generic
