import FVM.Tests.Core.Memory.VCGen

/-!
# Tests for `FVM.Core.Memory.Measure`

`@[lvcgen_measure]` on the toy memory of `FVM.Tests.Core.Memory.VCGen` (its store as an `@[lspec]`
specification), for a control-flow graph whose jumps carry a literal array of arguments:

* the attribute finds the measure's reader of the arguments (`natOf`, defined by pattern matching)
  and makes both irreducible, so that `rfl` no longer unfolds them, while `simp` by name still does;
  the names a walk unfolds are the measure, its reader, and the reads of a literal array
  (`measureNames`);
* `lvcgen` proves the graph total with the measure keyed by the graph's body, each decrease at a
  literal label rewritten by the measure's equations and closed as arithmetic (`countdown_total`);
  the control: with the measure untagged, the walk leaves both decreases.
-/

namespace FVM.Tests.Core.Memory.Measure

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.VCGen MemModel MProp

/-- A value of the arguments: a number, or none. -/
def natOf : Option Nat → Nat
  | some n => n
  | none => 0

/-- A countdown as a control-flow graph: label `0` enters label `1` with the counter `k` in its
arguments; label `1` stores the counter into the cell `l` while it is positive, and jumps back with
one less. -/
def countdown (l : Nat × Nat) (k : Nat) :
    Nat × Array (Option Nat) → BM Nat (Array (Option Nat)) (SemM TErr TM Unit) Unit
  | (0, _) => ExceptT.mk (Pure.pure (.error (1, #[some k])))
  | (_ + 1, ρ) => ExceptT.mk (if natOf (ρ.getD 0 none) > 0 then
      op (.store l (natOf (ρ.getD 0 none))) >>= fun _ =>
        Pure.pure (.error (1, #[some (natOf (ρ.getD 0 none) - 1)]))
    else Pure.pure (.ok ()))

/-- The measure: label `0` above every round of label `1`, a round of label `1` by its counter. -/
def μ (k : Nat) : Nat × Array (Option Nat) → Nat
  | (0, _) => k + 1
  | (_ + 1, ρ) => natOf (ρ.getD 0 none)

section

attribute [local lvcgen_measure] μ

/-- The measure and its reader are irreducible: `rfl` does not unfold them, `simp` by name does. -/
example : μ 3 (1, #[some 2]) = 2 := by
  fail_if_success rfl
  simp [μ, natOf]

open Lean in
-- the names a walk unfolds: the reads of a literal array, the measure and its reader
run_meta do
  let ns ← FVM.Memory.VCGen.measureNames
  unless ns == #[``VCGen.getD_toArray_cons_zero, ``VCGen.getD_toArray_cons_succ, ``μ, ``natOf] do
    throwError "measureNames: {ns}"

/-- **The countdown, total, by `lvcgen` alone**: the cut map is the cell owned at some value, the
measure `μ k` keyed by the graph's body; at each jump, the walk rewrites the measure at the literal
labels and arguments by its equations, and the decrease is arithmetic. -/
theorem countdown_total (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple L (runBM (countdown l k) (0, #[])) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [countdown l k => (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, μ k)]

end

/-- The same measure, untagged. -/
def μ₀ (k : Nat) : Nat × Array (Option Nat) → Nat
  | (0, _) => k + 1
  | (_ + 1, ρ) => natOf (ρ.getD 0 none)

/-- The control: with the measure untagged, the walk leaves the decrease of each of the two jumps
to the proof, which unfolds the measure by hand. -/
example (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple L (runBM (countdown l k) (0, #[])) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [countdown l k => (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, μ₀ k)]
  all_goals
    simp only [μ₀, natOf.eq_1, VCGen.getD_toArray_cons_zero]
    omega

end FVM.Tests.Core.Memory.Measure
