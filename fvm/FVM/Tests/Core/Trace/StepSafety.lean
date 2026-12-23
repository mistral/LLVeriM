import FVM.Core.Trace.StepSafety

/-!
# Tests for `FVM.Core.Trace.StepSafety`

Toy event steps, read as step sequences without the trace base:

* a count up to `10` that halts with its counter: safe for `x ≤ 10` by the invariant rule, and for
  every end being `10` (`always_end_iff`); the search hits `5` after the events `0` to `4`, is
  clear with the end `10` for a test that picks nothing the run reaches, and is `unknown` when the
  fuel ends first, a verdict that more fuel would change;
* a ring, which counts modulo `4` forever: safe for `x < 4` by the invariant rule, though the run
  never halts, so the search is never clear; it hits `3` from `0`, and the hit refutes safety for
  `x < 3`;
* a test of the end: the step from `7` halts with a bad result in a variant of the count, and the
  search finds `7` by a test that reads the step;
* the search is exact (`findReach_hit_iff`, `findReach_clear_iff`): it hits `7` or an earlier state
  that the test picks, the first one being `5`, and the halting count is clear; more fuel keeps a
  verdict (`findReach_mono`); and the invariant rule is exact
  (`always_iff_inv`).
-/

namespace FVM.Tests.Core.Trace.StepSafety

open FVM

/-- `for (x = x; x < 10; x++) emit(x); return x` -/
def countSt : TStep Nat Nat Nat := fun x =>
  if x < 10 then ([x], .inl (x + 1)) else ([], .inr x)

/-- The count stays at or below `10` from every start at or below it, by the invariant rule. -/
theorem count_safe {x : Nat} (hx : x ≤ 10) : countSt.Always (· ≤ 10) x :=
  TStep.Always.of_inv (· ≤ 10) hx
    (fun y y' es hy h => by
      unfold countSt at h
      split at h
      · cases h; omega
      · cases h)
    (fun _ h => h)

/-- Every end of the count from `0` is `10`: safety for the ends is a claim about every halt. -/
example : ∀ t r, countSt.Halts 0 t r → r = 10 := by
  refine TStep.always_end_iff.mp (TStep.Always.of_inv (· ≤ 10) (Nat.zero_le _) ?_ ?_)
  · intro y y' es hy h
    unfold countSt at h
    split at h
    · cases h; omega
    · cases h
  · intro y hy es r h
    unfold countSt at h
    split at h
    · cases h
    · cases h; omega

/-- The search hits `5`, after the events of the steps from `0` to `4`. -/
example : countSt.findReach (· == 5) 20 0 = .hit [0, 1, 2, 3, 4] 5 := rfl

/-- The search is clear, with the run's end, when the run halts within the fuel and reaches
nothing the test picks. -/
example : countSt.findReach (· > 10) 20 0 = .clear 10 := rfl

/-- A clear verdict is the run's end. -/
example : ∃ t, countSt.Halts 0 t 10 :=
  TStep.halts_of_findReach_clear (p := (· > 10)) (fuel := 20) rfl

/-- The fuel ends before the run halts or reaches a state the test picks. -/
example : countSt.findReach (· > 10) 3 0 = .unknown := rfl

/-- The search tests a state before it steps: with no fuel it still hits the start. -/
example : countSt.findReach (· == 0) 0 0 = .hit [] 0 := rfl

/-- A clear search proves safety. -/
example : countSt.Always (fun y => (y > 10 : Bool) = false) 0 :=
  TStep.always_of_findReach (fuel := 20) (r := 10) rfl

/-- A hit refutes safety for every property that the hit state breaks. -/
example : ¬ countSt.Always (· < 5) 0 :=
  TStep.not_always_of_findReach (p := (· == 5)) (fuel := 20) (t := [0, 1, 2, 3, 4]) (y := 5) rfl
    (fun y hy => by simp only [beq_eq_false_iff_ne]; omega)

/-! ## A ring -/

/-- `for (;;) { emit(x); x = (x + 1) % 4 }` -/
def ringSt : TStep Nat Nat Empty := fun x => ([x], .inl ((x + 1) % 4))

/-- The ring never leaves `0` to `3`, and never halts. -/
example : ringSt.Always (· < 4) 0 :=
  TStep.Always.of_inv (· < 4) (by decide)
    (fun _ y' _ _ h => by simp only [ringSt, Prod.mk.injEq, Sum.inl.injEq] at h; omega)
    (fun _ h => h)

/-- The run never halts, so a search that hits nothing never ends clear. -/
example : ringSt.findReach (· == 7) 50 0 = .unknown := rfl

/-- The search hits `3` from `0`, so the ring is not safe for `x < 3`. -/
example : ringSt.findReach (· == 3) 5 0 = .hit [0, 1, 2] 3 := rfl

example : ¬ ringSt.Always (· < 3) 0 :=
  TStep.not_always_of_findReach (p := (· == 3)) (fuel := 5) (t := [0, 1, 2]) (y := 3) rfl
    (fun y hy => by simp only [beq_eq_false_iff_ne]; omega)

/-! ## A bad end -/

/-- A count whose step from `7` halts with the bad result `none`. -/
def faultSt : TStep Nat Nat (Option Nat) := fun x =>
  if x = 7 then ([], .inr none) else if x < 10 then ([x], .inl (x + 1)) else ([], .inr (some x))

/-- A test that reads the step: the step from the state halts with `none`. -/
def faultsNext (x : Nat) : Bool :=
  match faultSt x with
  | (_, .inr none) => true
  | _ => false

/-- The search finds the state whose step faults. -/
example : faultSt.findReach faultsNext 20 0 = .hit [0, 1, 2, 3, 4, 5, 6] 7 := rfl

/-- So the run is not safe for the ends that are not `none`. -/
example : ¬ faultSt.Always (fun y => ∀ es r, faultSt y = (es, .inr r) → r ≠ none) 0 :=
  TStep.not_always_of_findReach (p := faultsNext) (fuel := 20) (y := 7) rfl
    (fun y hy => by
      unfold faultsNext
      split
      · rename_i es h; exact absurd rfl (hy es none h)
      · rfl)

/-- From `8` the run halts with `some 10`, and the search is clear. -/
example : faultSt.findReach faultsNext 20 8 = .clear (some 10) := rfl

/-! ## Exactness -/

/-- The search misses no hit: a state that the run reaches and the test picks is found. -/
example : ∃ fuel t z, countSt.findReach (· ≥ 5) fuel 0 = .hit t z :=
  TStep.findReach_hit_iff.mpr ⟨[0, 1, 2, 3, 4, 5, 6], 7,
    .next _ 1 _ [0] _ rfl (.next _ 2 _ [1] _ rfl (.next _ 3 _ [2] _ rfl
      (.next _ 4 _ [3] _ rfl (.next _ 5 _ [4] _ rfl (.next _ 6 _ [5] _ rfl
        (.next _ 7 _ [6] [] rfl (.refl 7))))))), rfl⟩

/-- It finds the first state that the test picks, `5`, before `7`. -/
example : countSt.findReach (· ≥ 5) 20 0 = .hit [0, 1, 2, 3, 4] 5 := rfl

/-- A run that halts and is safe is clear with its end, with enough fuel. -/
example : ∃ fuel, countSt.findReach (· > 10) fuel 0 = .clear 10 :=
  TStep.findReach_clear_iff.mpr ⟨TStep.halts_of_findReach_clear (p := (· > 10)) (fuel := 20) rfl,
    TStep.always_of_findReach (fuel := 20) (r := 10) rfl⟩

/-- More fuel keeps a verdict other than `unknown`. -/
example (m : Nat) (hm : 20 ≤ m) : countSt.findReach (· > 10) m 0 = .clear 10 :=
  TStep.findReach_mono (n := 20)
    (by rw [show countSt.findReach (· > 10) 20 0 = .clear 10 from rfl]; nofun) hm

/-- The invariant rule is exact: safety gives an invariant that implies the property. -/
example : ∃ Inv : Nat → Prop, Inv 0 ∧
    (∀ y y' es, Inv y → countSt y = (es, .inl y') → Inv y') ∧ ∀ y, Inv y → y ≤ 10 :=
  TStep.always_iff_inv.mp (count_safe (Nat.zero_le _))

end FVM.Tests.Core.Trace.StepSafety
