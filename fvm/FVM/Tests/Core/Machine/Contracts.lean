import FVM.Core.Machine.Contracts
import FVM.Core.Logic.Measure
import FVM.Tests.Core.Logic.Calls
import FVM.Tests.Core.Logic.Jumps

/-!
# Tests of `FVM.Core.Machine.Contracts`

A frame semantics over the stand-in monad `SM` of the program-logic tests whose call of `n` returns
`n` plus the result of its call of `n - 1` (and `0` for `0`), so that `callBig F n` is the
triangular number of `n`. Its primitives get specs read off their definitions (`triple_of_eq`).
Its contract is proved on the big step by one fixpoint induction
(`callBig_rec_partial`), with the contract of the call inside as the induction hypothesis and the
activation's frame loop by `vcgen`; the ghost form (`callBig_rec_partial_ghost`) keeps the caller's
state, its induction hypothesis taken by hand at the caller's ghost, which the total forms below
pass to `vcgen` as it is; the total form (`callBig_rec_total`) leaves the decrease `n - 1 < n` at
the call, and so does its well-founded form (`callBig_rec_total_wf`) at `Nat`'s `<`; the total ghost
form (`callBig_rec_total_ghost`, and `callBig_rec_total_ghost_wf` at `Nat`'s `<`) keeps the caller's
state and leaves the same decrease. Then counters in memory: a counting loop whose activation's
frame loop has a measure that reads the counter (`Spec.iter_total_variant`), a recursion bounded by
a counter, measured at each call by a `Variant` (`callBig_rec_total_variant`), and a recursion on a
choice whose contracts are indexed by the counter at entry, a ghost that changes at each call
(`callBig_rec_total_ghost_wf` at `Measure.lexNat`, `vcgen [ih]`). The partial contract is proved
again by `callBig_induct_le` (`FVM.Core.Machine.Frame`), whose step also has the approximant below
the big step.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Machine.Contracts

open FVM FVM.Tests.Core.Logic FVM.Tests.Core.Logic.Calls

/-- A call of `n` returns `n` plus the result of its call of `n - 1`, and `0` for `0`. -/
def fstep (fr : Nat) : SM (Nat ⊕ (Nat ⊕ (Nat × Nat))) :=
  if fr = 0 then pure (.inr (.inl 0)) else pure (.inr (.inr (fr - 1, fr)))

def resume (susp r : Nat) : SM (Nat ⊕ Nat) := pure (.inr (r + susp))

def F : FrameSem SM Nat Nat Nat := ⟨pure, fstep, resume⟩

#guard observe (callBig F 4) == some (some 10)

/-! `vcgen` matches specs on programs, so `F`'s primitives get transformer-style specs read off
their definitions (`triple_of_eq`). -/

@[spec] theorem F_init (c : Nat) (Q : Nat → Assn) (E : EP) :
    Triple (F.init c) (wp (pure c : SM Nat) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem F_fstep (fr : Nat) (Q : Nat ⊕ (Nat ⊕ (Nat × Nat)) → Assn) (E : EP) :
    Triple (F.fstep fr)
      (wp (if fr = 0 then pure (.inr (.inl 0)) else pure (.inr (.inr (fr - 1, fr))) :
        SM (Nat ⊕ (Nat ⊕ (Nat × Nat)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem F_resume (susp r : Nat) (Q : Nat ⊕ Nat → Assn) (E : EP) :
    Triple (F.resume susp r) (wp (pure (.inr (r + susp)) : SM (Nat ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

theorem sum_partial :
    ∀ n, ⦃ fun _ _ => True ⦄ callBig F n ⦃ fun r _ _ => 2 * r = n * (n + 1); partialEP ⦄ := by
  refine callBig_rec_partial F _ _ (fun _ _ _ _ => trivial) ?_
  intro X ih n
  vcgen [bigStep, bigK, ih] invariants
  | inv1 => fun fr _ _ => fr = n
  all_goals grind [tri_arith]

theorem sum_frame :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ callBig F n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); partialEP ⦄ := by
  refine callBig_rec_partial_ghost F _ _ (fun _ _ _ _ _ => trivial) ?_
  intro X ih n s₀
  have ih' := fun c => ih c s₀
  vcgen [bigStep, bigK, ih'] invariants
  | inv1 => fun fr _ s => fr = n ∧ s = s₀
  all_goals grind [tri_arith]

theorem sum_total :
    ∀ n, ⦃ fun _ _ => True ⦄ callBig F n ⦃ fun r _ _ => 2 * r = n * (n + 1); totalEP ⦄ := by
  refine callBig_rec_total F _ _ id ?_
  intro n ih
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ _ => fr = n
  | inv2 => fun fr => if fr = n then 1 else 0
  all_goals grind [tri_arith]

theorem sum_total_wf :
    ∀ n, ⦃ fun _ _ => True ⦄ callBig F n ⦃ fun r _ _ => 2 * r = n * (n + 1); totalEP ⦄ := by
  refine callBig_rec_total_wf (rel := (· < ·)) Nat.lt_wfRel.wf F _ _ id ?_
  intro n ih
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ _ => fr = n
  | inv2 => fun fr => if fr = n then 1 else 0
  all_goals grind [tri_arith]

theorem sum_frame_total :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ callBig F n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); totalEP ⦄ := by
  refine callBig_rec_total_ghost F _ _ (fun n _ => n) ?_
  intro n s₀ ih
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ s => fr = n ∧ s = s₀
  | inv2 => fun fr => if fr = n then 1 else 0
  all_goals grind [tri_arith]

theorem sum_frame_total_wf :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ callBig F n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); totalEP ⦄ := by
  refine callBig_rec_total_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf F _ _ (fun n _ => n) ?_
  intro n s₀ ih
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ s => fr = n ∧ s = s₀
  | inv2 => fun fr => if fr = n then 1 else 0
  all_goals grind [tri_arith]

/-- `callBig_induct_le` with the contract as the motive, admissible by `admissible_triple_fun`:
its step has the approximant `X` below `callBig F` as well, which this contract does not need. -/
theorem sum_partial_le :
    ∀ n, ⦃ fun _ _ => True ⦄ callBig F n ⦃ fun r _ _ => 2 * r = n * (n + 1); partialEP ⦄ := by
  refine callBig_induct_le F
    (fun X => ∀ n, ⦃ fun _ _ => True ⦄ X n ⦃ fun r _ _ => 2 * r = n * (n + 1); partialEP ⦄)
    (admissible_triple_fun _ _ _ fun _ _ _ _ => trivial) ?_
  intro X _ ih n
  vcgen [bigStep, bigK, ih] invariants
  | inv1 => fun fr _ _ => fr = n
  all_goals grind [tri_arith]

/-! ## Counters in the state

Frame semantics whose frames are block numbers, the counters kept in memory: no measure on frames
or calls decreases, the measure reads the memory. -/

/-- `mem[0] = 0`, then frame `1`. -/
def cntInit (_ : Unit) : SM Nat := do
  store 0 0
  pure 1

/-- `1: if mem[0] < 10 then 2 else ret mem[0]`; `2: mem[0]++; 1`. -/
def cntStep (fr : Nat) : SM (Nat ⊕ (Nat ⊕ (Unit × Nat))) :=
  if fr = 1 then do
    let i ← Jumps.load 0
    if i < 10 then pure (.inl 2) else pure (.inr (.inl i))
  else do
    let i ← Jumps.load 0
    store 0 (i + 1)
    pure (.inl 1)

/-- A callee's result ends the frame with it. -/
def passOn (_ r : Nat) : SM (Nat ⊕ Nat) := pure (.inr r)

/-- The counting loop, its counter in memory. -/
def cntF : FrameSem SM Unit Nat Nat := ⟨cntInit, cntStep, passOn⟩

@[spec] theorem cntF_init (c : Unit) (Q : Nat → Assn) (E : EP) :
    Triple (cntF.init c) (wp (cntInit c) Q E) Q E := triple_of_eq rfl Q E
@[spec] theorem cntF_fstep (fr : Nat) (Q : Nat ⊕ (Nat ⊕ (Unit × Nat)) → Assn) (E : EP) :
    Triple (cntF.fstep fr) (wp (cntStep fr) Q E) Q E := triple_of_eq rfl Q E
@[spec] theorem cntF_resume (fr r : Nat) (Q : Nat ⊕ Nat → Assn) (E : EP) :
    Triple (cntF.resume fr r) (wp (passOn fr r) Q E) Q E := triple_of_eq rfl Q E

/-- The activation's frame loop with a measure that reads the counter (`Spec.iter_total_variant`),
twice the rounds left plus one at the test: `grind` closes every VC. -/
theorem cnt_total : ⦃ fun _ _ => True ⦄ callBig cntF () ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  refine callBig_rec_total cntF (fun _ _ _ => True) (fun _ r _ _ => r = 10) (fun _ => 0)
    (fun c ih => ?_) ()
  vcgen [bigStep, bigK, ih, cntInit, cntStep, passOn, Jumps.load, store,
    Spec.iter_total_variant] invariants
  | inv1 => fun fr _ s => s.mem 0 ≤ 10 ∧ (fr = 1 ∨ fr = 2 ∧ s.mem 0 < 10)
  | inv2 => .ofMeasure fun (fr : Nat) (_ : Rd) (s : St) =>
      2 * (10 - s.mem 0) + (if fr = 1 then 1 else 0)
  all_goals grind

/-- `0: if mem[0] > 0 then (mem[0]--; call f, suspended at 1) else ret 0`. -/
def downStep (fr : Nat) : SM (Nat ⊕ (Nat ⊕ (Unit × Nat))) :=
  if fr = 0 then do
    let i ← Jumps.load 0
    if 0 < i then do
      store 0 (i - 1)
      pure (.inr (.inr ((), 1)))
    else pure (.inr (.inl 0))
  else pure (.inr (.inl 0))

/-- `f() { if (mem[0] > 0) { mem[0]--; return f() } else return 0 }`: recursion bounded by a
counter in memory, its call carrying nothing. -/
def downF : FrameSem SM Unit Nat Nat := ⟨fun _ => pure 0, downStep, passOn⟩

@[spec] theorem downF_init (c : Unit) (Q : Nat → Assn) (E : EP) :
    Triple (downF.init c) (wp (pure 0 : SM Nat) Q E) Q E := triple_of_eq rfl Q E
@[spec] theorem downF_fstep (fr : Nat) (Q : Nat ⊕ (Nat ⊕ (Unit × Nat)) → Assn) (E : EP) :
    Triple (downF.fstep fr) (wp (downStep fr) Q E) Q E := triple_of_eq rfl Q E
@[spec] theorem downF_resume (fr r : Nat) (Q : Nat ⊕ Nat → Assn) (E : EP) :
    Triple (downF.resume fr r) (wp (passOn fr r) Q E) Q E := triple_of_eq rfl Q E

/-- A measure on calls that reads the counter at each call (`callBig_rec_total_variant`): the
contract assumed at the call leaves the decrease from the state there. -/
theorem down_total :
    ∀ c, ⦃ fun _ _ => True ⦄ callBig downF c ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  refine callBig_rec_total_variant downF _ _
    (.ofMeasure fun (_ : Unit) (_ : Rd) (s : St) => s.mem 0) ?_
  intro c n ih
  vcgen [bigStep, bigK, ih, downStep, passOn, Jumps.load, store, Spec.iter_total] invariants
  | inv1 => fun fr _ s => fr = 0 ∧ s.mem 0 = n
  | inv2 => fun _ => 0
  all_goals grind

/-- `main() { mem[0] = choose; return f() }`, frame `10` (call `true`), above `f` (call `false`). -/
def recStep (fr : Nat) : SM (Nat ⊕ (Nat ⊕ (Bool × Nat))) :=
  if fr = 10 then do
    store 0 (← choose)
    pure (.inr (.inr (false, 11)))
  else if fr = 0 then do
    let i ← Jumps.load 0
    if 0 < i then do
      store 0 (i - 1)
      pure (.inr (.inr (false, 1)))
    else pure (.inr (.inl 0))
  else pure (.inr (.inl 0))

/-- Recursion on a choice: `main` sets the counter from the oracle, then calls `f`. -/
def recF : FrameSem SM Bool Nat Nat := ⟨fun c => pure (if c then 10 else 0), recStep, passOn⟩

@[spec] theorem recF_init (c : Bool) (Q : Nat → Assn) (E : EP) :
    Triple (recF.init c) (wp (pure (if c then 10 else 0) : SM Nat) Q E) Q E :=
  triple_of_eq rfl Q E
@[spec] theorem recF_fstep (fr : Nat) (Q : Nat ⊕ (Nat ⊕ (Bool × Nat)) → Assn) (E : EP) :
    Triple (recF.fstep fr) (wp (recStep fr) Q E) Q E := triple_of_eq rfl Q E
@[spec] theorem recF_resume (fr r : Nat) (Q : Nat ⊕ Nat → Assn) (E : EP) :
    Triple (recF.resume fr r) (wp (passOn fr r) Q E) Q E := triple_of_eq rfl Q E

/-- Contracts indexed by the counter at entry, a ghost that the oracle sets at `main`'s call of `f`
and each call of `f` lowers (`callBig_rec_total_ghost_wf` at `Measure.lexNat`, `main` above every
call of `f`): `vcgen [ih]` finds the callee's ghost from its precondition at each call. -/
theorem rec_total :
    ∀ c (g : Nat), ⦃ fun _ s => s.mem 0 = g ⦄ callBig recF c
      ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  refine callBig_rec_total_ghost_wf (rel := Measure.lexNat.rel) Measure.lexNat_wf recF _ _
    (fun c g => if c then (1, 0) else (0, g)) ?_
  intro c g ih
  vcgen [bigStep, bigK, ih, recStep, passOn, choose, Jumps.load, store, Spec.iter_total]
    invariants
  | inv1 => fun fr _ s => (c = true ∧ fr = 10) ∨ (c = false ∧ fr = 0 ∧ s.mem 0 = g)
  | inv2 => fun _ => 0
  all_goals grind [Measure.lexNat_rel_iff]

end FVM.Tests.Core.Machine.Contracts
