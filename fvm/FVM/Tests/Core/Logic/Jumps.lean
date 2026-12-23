import FVM.Core.Logic.Jumps
import FVM.Core.Logic.Measure
import FVM.Core.Order
import FVM.Tests.Core.Logic.Support
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Logic.Jumps`

Jumps as exceptions: a CFG is a block function `Label × Args → BM Label Args m R` whose blocks
`jump` to literal targets, run by `runBM`. `vcgen` proves it through `Spec.runBM_partial` (the cut
map as an invariant hole) with no `simp only` pre-pass, and emits **one VC per edge**, checked with
`vcs_eq`:

* the sum loop as a two-block CFG (header and body): partial correctness, and total correctness
  through `Spec.runBM_total` (a decrease VC and an invariant VC per edge), with the lexicographic
  measure packed into one `Nat`, and through `Spec.runBM_total_wf` with the pair itself
  (`Measure.lexNat`);
* a CFG with a join (a diamond whose two arms jump to one block) and a UB check: the join block is
  verified once, from its cut-map entry, not once per path;
* a counting loop whose counter is kept in the state, not passed along the jumps: total
  correctness with a cut map indexed by a ghost measure (`runBM_total_ghost`), each jump landing at
  a smaller index, the join over indices unfolded to an existential after `vcgen`; the same through
  `vcgen` with the indexed cut map as a hole (`Spec.runBM_total_ghost`, and
  `Spec.runBM_total_ghost_wf` at `Measure.lexNat`, the entry first in the order), whose joins a
  `simp only` step unfolds before `grind`, and with a measure that reads the counter
  (`Spec.runBM_total_variant`, and `runBM_total_variant` applied directly), whose VCs `grind`
  closes with no witness;
* a block in isolation: `vcgen` emits the cut map at each literal target;
* `blockStep` normal forms and the executable runner (`#guard`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Logic.Jumps

open FVM FVM.Tests.Core.Logic

/-! ## The sum loop as a CFG

```
b0(i, acc, n):  if i < n then br b1(i, acc, n) else ret acc     -- header, a cut point
b1(i, acc, n):  x = choose; mem[i] = acc + x·0; br b0(i + 1, acc + i, n)
```
-/

abbrev B := BM Nat (Nat × Nat × Nat) SM

def sumCfg : Nat × (Nat × Nat × Nat) → B Nat
  | (0, (i, acc, n)) => if i < n then jump 1 (i, acc, n) else pure acc
  | (1, (i, acc, n)) => do
    let x ← (choose : SM Nat)
    (store i (acc + x * 0) : SM Unit)
    jump 0 (i + 1, acc + i, n)
  | _ => (throw Out.ill : SM Nat)

/-- The cut map: the loop invariant at the header, plus `i < n` in the body. -/
def sumCut (n : Nat) : Nat × (Nat × Nat × Nat) → Prop
  | (0, (i, acc, n')) => n' = n ∧ i ≤ n ∧ 2 * acc + i = i * i
  | (1, (i, acc, n')) => n' = n ∧ i < n ∧ 2 * acc + i = i * i
  | _ => False

#guard observe (runBM sumCfg (0, (0, 0, 5))) == some (some 10)
#guard observe (runBM sumCfg (7, (0, 0, 5))) == some none

/-- Partial correctness: entry, divergence side condition, the header's two out-edges, the body's
back edge, and the unlisted labels (excluded by the cut map): six VCs. -/
theorem sum_partial (n : Nat) :
    ⦃ fun _ _ => True ⦄ runBM sumCfg (0, (0, 0, n))
    ⦃ fun r _ _ => 2 * r + n = n * n; partialEP ⦄ := by
  vcgen [sumCfg, choose, store] invariants
  | inv1 => fun j _ _ => sumCut n j
  vcs_eq 6
  all_goals grind [sumCut]

/-- Total correctness: each edge gives a decrease VC and an invariant VC. The measure is
lexicographic (passes left through the loop, then header before body), packed into one `Nat`. -/
theorem sum_total (n : Nat) :
    ⦃ fun _ _ => True ⦄ runBM sumCfg (0, (0, 0, n))
    ⦃ fun r _ _ => 2 * r + n = n * n; totalEP ⦄ := by
  vcgen [sumCfg, choose, store, Spec.runBM_total] invariants
  | inv1 => fun j _ _ => sumCut n j
  | inv2 => fun j => match j with
    | (0, (i, _, n')) => 2 * (n' - i) + 1
    | (_, (i, _, n')) => 2 * (n' - i)
  vcs_eq 7
  all_goals grind [sumCut]

/-- The same with the lexicographic measure as a pair (`Spec.runBM_total_wf` at
`Measure.lexNat`): the passes left through the loop, then the header before the body. The same
seven VCs. -/
theorem sum_total_lex (n : Nat) :
    ⦃ fun _ _ => True ⦄ runBM sumCfg (0, (0, 0, n))
    ⦃ fun r _ _ => 2 * r + n = n * n; totalEP ⦄ := by
  vcgen [sumCfg, choose, store, Spec.runBM_total_wf Measure.lexNat_wf] invariants
  | inv1 => fun j _ _ => sumCut n j
  | inv2 => fun j => match j with
    | (0, (i, _, n')) => (n' - i, 1)
    | (_, (i, _, n')) => (n' - i, 0)
  vcs_eq 7
  all_goals grind [sumCut]

/-! ## A CFG with a join

```
b0(x):  if x < 10 then br b1(x) else br b2(x)
b1(x):  br b3(x + 1)
b2(x):  if x = 0 then UB; br b3(x - 1)
b3(y):  ret y                         -- the join: two predecessors
```

Every block entry is a cut point, so the join `b3` is verified once from its cut-map entry instead
of once per path (docs: program-logic layer, "Jumps as exceptions").
-/

abbrev BJ := BM Nat Nat SM

def diamond : Nat × Nat → BJ Nat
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

#guard observe (runBM diamond (0, 3)) == some (some 4)
#guard observe (runBM diamond (0, 12)) == some (some 11)

/-- The diamond: entry, divergence side condition, four edges (`b0 → b1`, `b0 → b2`, `b1 → b3`,
`b2 → b3`), the UB site in `b2`, the return in `b3`, and the unlisted labels: nine VCs. The join
contributes one VC (its return), whatever the number of paths into it. -/
theorem diamond_partial (x₀ : Nat) :
    ⦃ fun _ _ => True ⦄ runBM diamond (0, x₀) ⦃ fun r _ _ => r = f x₀; partialEP ⦄ := by
  vcgen [diamond] invariants
  | inv1 => fun j _ _ => diamondCut x₀ j
  vcs_eq 9
  all_goals grind [diamondCut, f]

/-! ## A counter in the state: a ghost measure

```
b0:     mem[0] = 0; br b1
b1:     i = mem[0]; if i < 10 then br b2 else ret i
b2:     i = mem[0]; mem[0] = i + 1; br b1
```

The jumps carry nothing, so no measure on jumps decreases; the measure reads the counter in the
state, through the index of the cut map.
-/

abbrev BU := BM Nat Unit SM

/-- A load from memory. -/
def load (a : Nat) : SM Nat := do
  let s ← get
  pure (s.mem a)

def countCfg : Nat × Unit → BU Nat
  | (0, ()) => do
    (store 0 0 : SM Unit)
    jump 1 ()
  | (1, ()) => do
    let i ← (load 0 : SM Nat)
    if i < 10 then jump 2 () else pure i
  | (2, ()) => do
    let i ← (load 0 : SM Nat)
    (store 0 (i + 1) : SM Unit)
    jump 1 ()
  | _ => (throw Out.ill : SM Nat)

/-- The cut map indexed by the measure: twice the rounds left, plus one at the header; above every
loop index at the entry. -/
def countCut : Nat × Unit → Nat → Assn
  | (0, ()), n => fun _ _ => n = 22
  | (1, ()), n => fun _ s => s.mem 0 ≤ 10 ∧ n = 2 * (10 - s.mem 0) + 1
  | (2, ()), n => fun _ s => s.mem 0 < 10 ∧ n = 2 * (10 - s.mem 0)
  | _, _ => fun _ _ => False

#guard observe (runBM countCfg (0, ())) == some (some 10)

/-- The blocks, entered at an index, return `10` or jump into the cut map at a smaller index;
`vcgen` leaves the join over indices, which unfolds to an existential. -/
theorem count_blocks (j : Nat × Unit) (n : Nat) :
    ⦃ countCut j n ⦄ countCfg j
    ⦃ fun r _ _ => r = 10; (fun j' => ⨆ n', ⌜n' < n⌝ ⊓ countCut j' n', totalEP) ⦄ := by
  vcgen [countCfg, load, store]
  all_goals subst_vars
  all_goals simp only [countCut, iSup_apply, iSup_prop_eq_exists, meet_apply_2,
    CompleteLattice.ofProp_apply_2, ite_true] at *
  all_goals first | omega | (refine ⟨_, ?_, ?_, rfl⟩ <;> omega)

/-- Total correctness from the entry at index `22` (`runBM_total_ghost`). -/
theorem count_total :
    ⦃ countCut (0, ()) 22 ⦄ runBM countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ :=
  runBM_total_ghost countCut count_blocks (0, ()) 22

/-- The same through `vcgen`, the indexed cut map as a hole (`Spec.runBM_total_ghost`), from any
state: the entry and each jump leave a join over indices, an existential once unfolded, which the
one-point rules close where the cut map pins its index by an equation. -/
theorem count_total_ghost_spec :
    ⦃ fun _ _ => True ⦄ runBM countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  vcgen [countCfg, load, store, Spec.runBM_total_ghost] invariants
  | inv1 => countCut
  all_goals simp only [countCut, iSup_apply, iSup_prop_eq_exists, meet_apply_2,
    CompleteLattice.ofProp_apply_2, exists_eq_right_right] at *
  all_goals grind

/-- The same with a measure that reads the counter (`Spec.runBM_total_variant`): the cut map and
the measure are holes, and `grind` closes every VC, with no witness to give. -/
theorem count_total_variant :
    ⦃ fun _ _ => True ⦄ runBM countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  vcgen [countCfg, load, store, Spec.runBM_total_variant] invariants
  | inv1 => fun j _ s => j.1 = 0 ∨ j.1 = 1 ∧ s.mem 0 ≤ 10 ∨ j.1 = 2 ∧ s.mem 0 < 10
  | inv2 => .ofMeasure fun (j : Nat × Unit) (_ : Rd) (s : St) =>
      if j.1 = 0 then 22 else if j.1 = 1 then 2 * (10 - s.mem 0) + 1 else 2 * (10 - s.mem 0)
  all_goals grind

/-- The cut map of `count_total_variant`, without its measure. -/
def countInv (j : Nat × Unit) : Assn := fun _ s =>
  j.1 = 0 ∨ j.1 = 1 ∧ s.mem 0 ≤ 10 ∨ j.1 = 2 ∧ s.mem 0 < 10

/-- The rule itself, `runBM_total_variant`, applied directly: each block's triple by `vcgen`. -/
example : ⦃ countInv (0, ()) ⦄ runBM countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ :=
  runBM_total_variant countInv (.ofMeasure fun (j : Nat × Unit) (_ : Rd) (s : St) =>
      if j.1 = 0 then 22 else if j.1 = 1 then 2 * (10 - s.mem 0) + 1 else 2 * (10 - s.mem 0))
    (fun _ _ => by vcgen [countCfg, load, store]; all_goals grind [countInv]) (0, ())

/-- The cut map indexed by a pair at the lexicographic order: the entry at `(1, 0)`, first in the
order before every index of the loop, `(0, k)`. -/
def countCutLex : Nat × Unit → Nat × Nat → Assn
  | (0, ()), n => fun _ _ => n = (1, 0)
  | (1, ()), n => fun _ s => s.mem 0 ≤ 10 ∧ n = (0, 2 * (10 - s.mem 0) + 1)
  | (2, ()), n => fun _ s => s.mem 0 < 10 ∧ n = (0, 2 * (10 - s.mem 0))
  | _, _ => fun _ _ => False

/-- `Spec.runBM_total_ghost_wf` at `Measure.lexNat`, the indexed cut map as a hole. -/
theorem count_total_lex :
    ⦃ fun _ _ => True ⦄ runBM countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ := by
  vcgen [countCfg, load, store, Spec.runBM_total_ghost_wf Measure.lexNat_wf] invariants
  | inv1 => countCutLex
  all_goals simp only [countCutLex, iSup_apply, iSup_prop_eq_exists, meet_apply_2,
    CompleteLattice.ofProp_apply_2, exists_eq_right_right] at *
  all_goals grind [Measure.lexNat_rel_iff]

/-! ## `blockStep` normal forms -/

example (r : Nat) : blockStep (pure r : B Nat) = pure (.inr r) := blockStep_pure r
example (l : Nat) (a : Nat × Nat × Nat) :
    blockStep (jump l a : B Nat) = pure (.inl (l, a)) := blockStep_jump l a
example (x : SM Nat) : blockStep (liftM x : B Nat) = (x >>= fun r => pure (.inr r)) :=
  blockStep_lift x

end FVM.Tests.Core.Logic.Jumps
