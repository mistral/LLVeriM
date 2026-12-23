import FVM.Core.Logic
import FVM.Core.Order
import FVM.Tests.Core.Logic.Support
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Logic.Calls`, and calls through `@[spec]`

* **A caller using the callee's `@[spec]`**: the diamond CFG's contract is proved once and
  registered; `caller` calls it twice around a store, and `vcgen` proves `caller` without
  unfolding the callee. The contract says the callee leaves the state unchanged, so the caller's
  facts about memory survive the call (a fixed-postcondition contract otherwise loses them;
  docs: program-logic layer, "Contracts of recursive functions").
* **Recursion**: `tri n = n + tri (n - 1)`, whose body is a CFG with a mid-block recursive call,
  is a `partial_fixpoint` accepted with one monotonicity lemma for its block function (proved by
  `monotonicity`, through `monotone_runBM` and `monotone_liftM_BM`). Partial correctness by
  `rec_partial` (one fixpoint induction; the induction hypothesis is the callee spec), total
  correctness by `rec_total` (the decrease is a VC at the call site). The proved contract is then a
  `@[spec]` used by a caller.
* **A lexicographic measure on calls**: Ackermann's function, whose arguments decrease only in the
  lexicographic order (the second grows when the first drops), by `rec_total_wf` at
  `Measure.lexNat`: one decrease VC per call.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Logic.Calls

open FVM FVM.Tests.Core.Logic

/-! ## A caller of a CFG through its `@[spec]` -/

def diamond : Nat × Nat → BM Nat Nat SM Nat
  | (0, x) => if x < 10 then jump 1 x else jump 2 x
  | (1, x) => jump 3 (x + 1)
  | (2, x) => do
    if x = 0 then (throw Out.ub : SM Unit)
    jump 3 (x - 1)
  | (3, y) => pure y
  | _ => (throw Out.ill : SM Nat)

def f (x : Nat) : Nat := if x < 10 then x + 1 else x - 1

def diamondCut (x₀ : Nat) : Nat × Nat → Prop
  | (0, x) => x = x₀
  | (1, x) => x = x₀ ∧ x < 10
  | (2, x) => x = x₀ ∧ 10 ≤ x
  | (3, y) => y = f x₀
  | _ => False

/-- The callee's contract, proved once: it returns `f x₀`, leaves the state unchanged, and is
UB-free. -/
@[spec] theorem diamond_spec (x₀ : Nat) (s₀ : St) :
    ⦃ fun _ s => s = s₀ ⦄ runBM diamond (0, x₀)
    ⦃ fun r _ s => r = f x₀ ∧ s = s₀; partialEP ⦄ := by
  vcgen [diamond] invariants
  | inv1 => fun j _ s => diamondCut x₀ j ∧ s = s₀
  all_goals grind [diamondCut, f]

def caller (x : Nat) : SM Nat := do
  let r ← runBM diamond (0, x)
  store 7 r
  let r' ← runBM diamond (0, r)
  pure (r + r')

#guard observe (caller 3) == some (some 9)

/-- `vcgen` uses `diamond_spec` at both call sites (it outranks the generic `Spec.runBM_partial`)
and never unfolds the callee: the calls' preconditions are met by the framing equality, and one VC
remains, the caller's postcondition. -/
theorem caller_spec (x : Nat) :
    ⦃ fun _ _ => True ⦄ caller x
    ⦃ fun r _ s => s.mem 7 = f x ∧ r = f x + f (f x); partialEP ⦄ := by
  vcgen [caller, store]
  vcs_eq 1
  all_goals simp_all

/-! ## Recursion: a CFG with a mid-block recursive call

```
tri(n):  b0: if n = 0 then br b1 else br b2(n)
         b1: ret 0
         b2(n): r = call tri(n - 1); ret n + r
```
-/

def triBody (call : Nat → SM Nat) : Nat × Nat → BM Nat Nat SM Nat
  | (0, n) => if n = 0 then jump 1 0 else jump 2 n
  | (1, _) => pure 0
  | (2, n) => do
    let r ← (call (n - 1) : SM Nat)
    pure (n + r)
  | _ => (throw Out.ill : SM Nat)

/-- The block function is monotone in the callee, so `partial_fixpoint` accepts `tri`: one
`monotonicity` per block, through `monotone_liftM_BM` at the call. -/
@[partial_fixpoint_monotone]
theorem monotone_triBody {γ : Sort _} [PartialOrder γ] (call : γ → Nat → SM Nat)
    (hcall : monotone call) : monotone (fun x => triBody (call x)) := by
  apply monotone_of_monotone_apply
  rintro ⟨_ | _ | _ | k, n⟩ <;> simp only [triBody, Nat.zero_add] <;> repeat monotonicity
  · exact monotone_apply _ _ hcall
  · exact monotone_const _

def tri (n : Nat) : SM Nat := runBM (triBody tri) (0, n)
partial_fixpoint

#guard observe (tri 4) == some (some 10)

def triCut (n : Nat) : Nat × Nat → Prop
  | (0, n') => n' = n
  | (1, _) => n = 0
  | (2, n') => n' = n ∧ n ≠ 0
  | _ => False

/-- The one nonlinear step. -/
theorem tri_arith (n v : Nat) (hn : n ≠ 0) (h : 2 * v = (n - 1) * (n - 1 + 1)) :
    2 * (n + v) = n * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  grind

/-- Partial correctness: one fixpoint induction (`rec_partial`); inside, the CFG by `vcgen` with
the induction hypothesis as the spec of the recursive call. -/
theorem tri_partial :
    ∀ n, ⦃ fun _ _ => True ⦄ tri n ⦃ fun r _ _ => 2 * r = n * (n + 1); partialEP ⦄ := by
  refine rec_partial tri.fixpoint_induct _ _ (fun _ _ _ _ => trivial) ?_
  intro call ih n
  vcgen [triBody, ih] invariants
  | inv1 => fun j _ _ => triCut n j
  all_goals grind [triCut, tri_arith]

/-- Total correctness: `rec_total` assumes the contract only for smaller arguments, so the call in
`b2` leaves the decrease `n - 1 < n` as a VC; inside the body, `Spec.runBM_total` with a measure
on block labels. -/
theorem tri_total :
    ∀ n, ⦃ fun _ _ => True ⦄ tri n ⦃ fun r _ _ => 2 * r = n * (n + 1); totalEP ⦄ := by
  refine rec_total (F := fun g n => runBM (triBody g) (0, n)) tri.eq_1 _ _ id ?_
  intro n ih
  vcgen [triBody, ih, Spec.runBM_total] invariants
  | inv1 => fun j _ _ => triCut n j
  | inv2 => fun j => if j.1 = 0 then 1 else 0
  all_goals grind [triCut, tri_arith]

/-- The proved contract, registered: callers use it without unfolding `tri`. -/
@[spec] theorem tri_spec (n : Nat) :
    ⦃ fun _ _ => True ⦄ tri n ⦃ fun r _ _ => 2 * r = n * (n + 1); totalEP ⦄ :=
  tri_total n

def triTwice (n : Nat) : SM Nat := do
  let a ← tri n
  let b ← tri n
  pure (a + b)

theorem triTwice_spec (n : Nat) :
    ⦃ fun _ _ => True ⦄ triTwice n ⦃ fun r _ _ => r = n * (n + 1); totalEP ⦄ := by
  vcgen [triTwice]
  all_goals grind

/-! ## A lexicographic measure on calls -/

/-- Ackermann's function: `ack (m + 1, n + 1)` calls `ack (m + 1, n)`, then `ack` at a smaller `m`
with that result as its second argument. -/
def ack (c : Nat × Nat) : SM Nat :=
  match c with
  | (0, n) => pure (n + 1)
  | (m + 1, 0) => ack (m, 1)
  | (m + 1, n + 1) => do
    let r ← ack (m + 1, n)
    ack (m, r)
partial_fixpoint

#guard observe (ack (2, 3)) == some (some 9)

/-- Total correctness with the arguments as the measure, ordered lexicographically
(`rec_total_wf` at `Measure.lexNat`): each of the three calls leaves its decrease as a VC. -/
theorem ack_total :
    ∀ c, ⦃ fun _ _ => True ⦄ ack c ⦃ fun r _ _ => c.2 < r; totalEP ⦄ := by
  refine rec_total_wf (F := fun g c => match c with
    | (0, n) => pure (n + 1)
    | (m + 1, 0) => g (m, 1)
    | (m + 1, n + 1) => do
      let r ← g (m + 1, n)
      g (m, r)) Measure.lexNat_wf ack.eq_def _ _ id ?_
  rintro ⟨_ | m, _ | n⟩ ih <;> vcgen [ih] <;> grind

end FVM.Tests.Core.Logic.Calls
