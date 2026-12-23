import FVM.Core.Logic.Floyd
import FVM.Core.Logic.Measure
import FVM.Core.Order
import FVM.Tests.Core.Logic.Support
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Logic.Floyd`

The loop `acc = 0 + 1 + … + (n - 1)` with the invariant `2·acc + i = i·i`, as one `iter`:
* executed (`#guard`);
* partial correctness by `vcgen` with the invariant as a hole (`Spec.iter_partial`): exactly four
  VCs (entry, divergence side condition, back edge, exit);
* total correctness by `vcgen [Spec.iter_total]` with the invariant and the measure as holes: the
  back edge's VC carries the decrease;
* the rules applied directly (`iter_partial`, `iter_total`), with `vcgen` on the step;
* total correctness with a lexicographic measure (`Spec.iter_total_wf` at `Measure.lexNat`, and
  `iter_total_wf` applied directly) on a two-phase loop whose inner counter is reset to an oracle
  value;
* counters in the state, the loop state `()`: a loop counting up with a measure that reads the
  counter (`Spec.iter_total_variant`, and `iter_total_variant` applied directly) and with an
  invariant indexed by the rounds left (`Spec.iter_total_ghost`), whose joins over indices a
  `simp only` step unfolds before `grind`; a loop bounded by a choice; the two-phase loop with both
  counters in memory, its invariant indexed by the pair at the lexicographic order
  (`Spec.iter_total_ghost_wf` at `Measure.lexNat`);
* `grind` splits a meet of assertions applied to one to four states, as a hypothesis and as a goal.
  These examples check that `grind` can, not which lemma lets it: on Lean v4.35, `meet_eq_and_1` to
  `meet_eq_and_4` serve two states and more (Std's `@[grind =] meet_apply` already serves one), and
  the total-correctness examples above fail without it; on v4.36, Std's `grind norm` set splits
  applied meets with no FVM attribute;
* `grind` reads the measure's equation and its decrease off a `Variant.ofMeasure` met with a
  constant invariant, at one to four states (`evalsTo_ofMeasure_eq_1` to `evalsTo_ofMeasure_eq_4`,
  `evalsBelow_ofMeasure_eq_1` to `evalsBelow_ofMeasure_eq_4`); at three states, the assertions of
  the effects layer.

A loop over the trace base that emits an event per step, proved by `iter_partial` and by `vcgen`,
is in `FVM.Tests.Core.Trace.Partial`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Logic.Floyd

open FVM FVM.Tests.Core.Logic

/-- One step: read the oracle, store, then go round or exit. -/
def sumStep : Nat × Nat × Nat → SM ((Nat × Nat × Nat) ⊕ Nat)
  | (i, acc, n) => do
    let x ← choose
    store i (acc + x * 0)
    if i < n then pure (.inl (i + 1, acc + i, n)) else pure (.inr acc)

def sumLoop (n : Nat) : SM Nat := iter sumStep (0, 0, n)

/-- The loop invariant at a state `(i, acc, n')`. -/
def sumInv (n : Nat) : Nat × Nat × Nat → Prop
  | (i, acc, n') => n' = n ∧ i ≤ n ∧ 2 * acc + i = i * i

#guard observe (sumLoop 5) == some (some 10)
#guard observe (sumLoop 0) == some (some 0)

/-- Partial correctness: `vcgen` applies `Spec.iter_partial`, the invariant fills its hole. -/
theorem sumLoop_partial (n : Nat) :
    ⦃ fun _ _ => True ⦄ sumLoop n ⦃ fun r _ _ => 2 * r + n = n * n; partialEP ⦄ := by
  vcgen [sumLoop, sumStep, choose, store] invariants
  | inv1 => fun s _ _ => sumInv n s
  vcs_eq 4
  all_goals grind [sumInv]

/-- Total correctness: the measure `n' - i` decreases on the back edge; divergence is excluded. -/
theorem sumLoop_total (n : Nat) :
    ⦃ fun _ _ => True ⦄ sumLoop n ⦃ fun r _ _ => 2 * r + n = n * n; totalEP ⦄ := by
  vcgen [sumLoop, sumStep, choose, store, Spec.iter_total] invariants
  | inv1 => fun s _ _ => sumInv n s
  | inv2 => fun (i, _, n') => n' - i
  vcs_eq 3
  all_goals grind [sumInv]

/-- The rule applied directly: the step's VCs by `vcgen`, one per edge. -/
example (n : Nat) :
    ⦃ fun _ _ => True ⦄ sumLoop n ⦃ fun r _ _ => 2 * r + n = n * n; partialEP ⦄ := by
  refine ⟨fun o s _ => (iter_partial (m := SM) (fun x _ _ => sumInv n x)
    (fun _ _ _ _ => trivial) (fun x => ?_) (0, 0, n)).le_wp o s ⟨rfl, Nat.zero_le _, rfl⟩⟩
  obtain ⟨i, acc, n'⟩ := x
  vcgen [sumStep, choose, store]
  vcs_eq 2
  all_goals grind [sumInv]

example (n : Nat) :
    ⦃ fun _ _ => True ⦄ sumLoop n ⦃ fun r _ _ => 2 * r + n = n * n; totalEP ⦄ := by
  refine ⟨fun o s _ => (iter_total (m := SM) (fun x _ _ => sumInv n x) (fun (i, _, n') => n' - i)
    (fun x => ?_) (0, 0, n)).le_wp o s ⟨rfl, Nat.zero_le _, rfl⟩⟩
  obtain ⟨i, acc, n'⟩ := x
  vcgen [sumStep, choose, store]
  all_goals grind [sumInv]

/-! ## A loop with a lexicographic measure

Two phases: `y` counts down, and when it is spent `x` drops by one and `y` is reset to an oracle
value, unbounded. No `Nat` measure of the state bounds the remaining steps; the lexicographic
order on `(x, y)` decreases on every back edge (`iter_total_wf` at `Measure.lexNat`). -/

/-- One step of the two-phase loop. -/
def lexStep : Nat × Nat → SM ((Nat × Nat) ⊕ Unit)
  | (x, y) => do
    if y > 0 then pure (.inl (x, y - 1))
    else if x > 0 then do
      let y' ← choose
      pure (.inl (x - 1, y'))
    else pure (.inr ())

#guard observe (iter lexStep (3, 2)) == some (some ())

/-- Total correctness by `vcgen [Spec.iter_total_wf]`, the measure the state itself. -/
theorem lexLoop_total (x y : Nat) :
    ⦃ fun _ _ => True ⦄ iter lexStep (x, y) ⦃ fun _ _ _ => True; totalEP ⦄ := by
  vcgen [lexStep, choose, Spec.iter_total_wf Measure.lexNat_wf] invariants
  | inv1 => fun _ _ _ => True
  | inv2 => fun s => s
  all_goals simp only [meet_apply_2, Lean.Order.CompleteLattice.ofProp_apply_2, and_true]
  all_goals first
    | exact Measure.lexNat_right (by omega)
    | exact Measure.lexNat_left (by omega)
    | trivial

/-- The rule applied directly, with `vcgen` on the step: one decrease per back edge. -/
example (x y : Nat) :
    ⦃ fun _ _ => True ⦄ iter lexStep (x, y) ⦃ fun _ _ _ => True; totalEP ⦄ := by
  refine ⟨fun o s _ => (iter_total_wf (m := SM) Measure.lexNat_wf (fun _ _ _ => True) id
    (fun p => ?_) (x, y)).le_wp o s trivial⟩
  obtain ⟨x, y⟩ := p
  vcgen [lexStep, choose]
  all_goals simp only [meet_apply_2, Lean.Order.CompleteLattice.ofProp_apply_2, and_true]
  all_goals first
    | exact Measure.lexNat_right (by omega)
    | exact Measure.lexNat_left (by omega)
    | trivial

/-! ## Counters in the state

The loop state is `()`, so no measure on loop states decreases: the measure reads the counters
that the step keeps in memory. -/

/-- A read of memory. -/
def peek (a : Nat) : SM Nat := do
  let s ← get
  pure (s.mem a)

/-- `while mem[0] < 10 do mem[0] := mem[0] + 1; return mem[0]` -/
def upStep (_ : Unit) : SM (Unit ⊕ Nat) := do
  let i ← peek 0
  if i < 10 then do
    store 0 (i + 1)
    pure (.inl ())
  else pure (.inr i)

/-- With a measure that reads the counter (`Spec.iter_total_variant`): the invariant and the
measure are holes, and `grind` closes every VC. -/
theorem up_total_variant :
    ⦃ fun _ s => s.mem 0 ≤ 10 ⦄ iter upStep () ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  vcgen [upStep, peek, store, Spec.iter_total_variant] invariants
  | inv1 => fun _ _ s => s.mem 0 ≤ 10
  | inv2 => .ofMeasure fun (_ : Unit) (_ : Rd) (s : St) => 10 - s.mem 0
  all_goals grind

/-- The rule itself, `iter_total_variant`, applied directly: the step's triple by `vcgen`. -/
example : ⦃ fun _ s => s.mem 0 ≤ 10 ⦄ iter upStep () ⦃ fun r _ _ => r = 10; totalEP ⦄ :=
  iter_total_variant (step := upStep) (fun _ _ (s : St) => s.mem 0 ≤ 10)
    (.ofMeasure fun (_ : Unit) (_ : Rd) (s : St) => 10 - s.mem 0)
    (fun _ _ => by vcgen [upStep, peek, store]; all_goals grind) ()

/-- With the invariant indexed by the rounds left (`Spec.iter_total_ghost`): the entry and the back
edge leave a join over indices, which the one-point rules close, the index pinned by an
equation. -/
theorem up_total_ghost :
    ⦃ fun _ s => s.mem 0 ≤ 10 ⦄ iter upStep () ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  vcgen [upStep, peek, store, Spec.iter_total_ghost] invariants
  | inv1 => fun _ n _ s => s.mem 0 ≤ 10 ∧ n = 10 - s.mem 0
  all_goals try simp only [iSup_apply, iSup_prop_eq_exists, meet_apply_2,
    CompleteLattice.ofProp_apply_2, exists_eq_right, exists_eq_right_right] at *
  all_goals grind

/-- `x = choose; while (x > 0) x--`, with `x` in memory. -/
def downStep (_ : Unit) : SM (Unit ⊕ Unit) := do
  let x ← peek 0
  if 0 < x then do
    store 0 (x - 1)
    pure (.inl ())
  else pure (.inr ())

/-- A loop bounded by a choice: whatever the oracle answers, the loop ends with `x` at `0`. -/
theorem choice_total :
    ⦃ fun _ _ => True ⦄ (do store 0 (← choose); iter downStep ())
      ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  vcgen [downStep, peek, store, choose, Spec.iter_total_variant] invariants
  | inv1 => fun _ _ _ => True
  | inv2 => .ofMeasure fun (_ : Unit) (_ : Rd) (s : St) => s.mem 0
  all_goals grind

/-- The two-phase loop with `x` and `y` in memory, cells `0` and `1`: count `y` down, and when it is
spent lower `x` and reset `y` to an oracle value. -/
def lexMemStep (_ : Unit) : SM (Unit ⊕ Unit) := do
  let x ← peek 0
  let y ← peek 1
  if 0 < y then do
    store 1 (y - 1)
    pure (.inl ())
  else if 0 < x then do
    let v ← choose
    store 0 (x - 1)
    store 1 v
    pure (.inl ())
  else pure (.inr ())

/-- At the lexicographic order, its invariant indexed by the pair of cells
(`Spec.iter_total_ghost_wf` at `Measure.lexNat`). -/
theorem lexMem_total :
    ⦃ fun _ _ => True ⦄ iter lexMemStep () ⦃ fun _ _ _ => True; totalEP ⦄ := by
  vcgen [lexMemStep, peek, store, choose, Spec.iter_total_ghost_wf Measure.lexNat_wf] invariants
  | inv1 => fun _ n _ s => n = (s.mem 0, s.mem 1)
  all_goals simp only [iSup_apply, iSup_prop_eq_exists, meet_apply_2,
    exists_eq_right] at *
  all_goals grind [Measure.lexNat_rel_iff]

/-! `grind` splits an applied meet of assertions at one to four states, whichever lemma serves it
(see the module doc); the last two have the back edge's shape, a guard met with the invariant. -/

section MeetApply
variable {σ₁ σ₂ σ₃ σ₄ : Type}

example (P Q : σ₁ → Prop) (a : σ₁) (h : (P ⊓ Q) a) : Q a := by grind
example (P Q : σ₁ → Prop) (a : σ₁) (hp : P a) (hq : Q a) : (P ⊓ Q) a := by grind
example (P Q : σ₁ → σ₂ → Prop) (a : σ₁) (b : σ₂) (h : (P ⊓ Q) a b) : Q a b := by grind
example (P Q : σ₁ → σ₂ → Prop) (a : σ₁) (b : σ₂) (hp : P a b) (hq : Q a b) :
    (P ⊓ Q) a b := by grind
example (P Q : σ₁ → σ₂ → σ₃ → Prop) (a : σ₁) (b : σ₂) (c : σ₃) (h : (P ⊓ Q) a b c) :
    Q a b c := by grind
example (P Q : σ₁ → σ₂ → σ₃ → Prop) (a : σ₁) (b : σ₂) (c : σ₃) (hp : P a b c) (hq : Q a b c) :
    (P ⊓ Q) a b c := by grind
example (P Q : σ₁ → σ₂ → σ₃ → σ₄ → Prop) (a : σ₁) (b : σ₂) (c : σ₃) (d : σ₄)
    (h : (P ⊓ Q) a b c d) : Q a b c d := by grind
example (P Q : σ₁ → σ₂ → σ₃ → σ₄ → Prop) (a : σ₁) (b : σ₂) (c : σ₃) (d : σ₄)
    (hp : P a b c d) (hq : Q a b c d) : (P ⊓ Q) a b c d := by grind
example (I : σ₁ → σ₂ → Prop) (x y : Nat) (a : σ₁) (b : σ₂)
    (h : ((⌜x < y⌝ : σ₁ → σ₂ → Prop) ⊓ I) a b) : x < y ∧ I a b := by grind
example (I : σ₁ → σ₂ → Prop) (x y : Nat) (a : σ₁) (b : σ₂) (hlt : x < y) (hi : I a b) :
    ((⌜x < y⌝ : σ₁ → σ₂ → Prop) ⊓ I) a b := by grind

end MeetApply

/-! `grind` reads `μ.EvalsTo a n` and `μ.EvalsBelow a n` of `Variant.ofMeasure f`, met with a
constant invariant and applied to one to four states, as `f`'s equation and decrease. -/

section OfMeasure
variable {σ₁ σ₂ σ₃ σ₄ : Type}

example (f : Unit → σ₁ → Nat) (n : Nat) (a : σ₁)
    (h : ((Variant.ofMeasure (Pred := σ₁ → Prop) f).EvalsTo () n ⊓ fun _ => True) a) :
    f () a = n := by grind
example (f : Unit → σ₁ → Nat) (n : Nat) (a : σ₁) (h : f () a < n) :
    ((Variant.ofMeasure (Pred := σ₁ → Prop) f).EvalsBelow () n ⊓ fun _ => True) a := by grind
example (f : Unit → σ₁ → σ₂ → σ₃ → Nat) (n : Nat) (a : σ₁) (b : σ₂) (c : σ₃)
    (h : ((Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → Prop) f).EvalsTo () n ⊓
      fun _ _ _ => True) a b c) :
    f () a b c = n := by grind
example (f : Unit → σ₁ → σ₂ → σ₃ → Nat) (n : Nat) (a : σ₁) (b : σ₂) (c : σ₃)
    (h : f () a b c < n) :
    ((Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → Prop) f).EvalsBelow () n ⊓
      fun _ _ _ => True) a b c := by grind
example (f : Unit → σ₁ → σ₂ → σ₃ → σ₄ → Nat) (n : Nat) (a : σ₁) (b : σ₂) (c : σ₃) (d : σ₄)
    (h : ((Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → σ₄ → Prop) f).EvalsTo () n ⊓
      fun _ _ _ _ => True) a b c d) :
    f () a b c d = n := by grind
example (f : Unit → σ₁ → σ₂ → σ₃ → σ₄ → Nat) (n : Nat) (a : σ₁) (b : σ₂) (c : σ₃) (d : σ₄)
    (h : f () a b c d < n) :
    ((Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → σ₄ → Prop) f).EvalsBelow () n ⊓
      fun _ _ _ _ => True) a b c d := by grind

end OfMeasure

end FVM.Tests.Core.Logic.Floyd
