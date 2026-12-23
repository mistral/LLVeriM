import FVM.Tests.Core.Memory.VCGen

/-!
# A benchmark of `lvcgen`: a loop of stores, each beside seven owned cells

The toy memory as the whole state (`FVM.Tests.Core.Memory.VCGen`). Each round of the loop takes
eight steps that leave the memory alone (`next`, a `wp`-style `@[lspec_pres]` specification, which
keeps the precondition), then stores into each of eight owned cells, the seven others beside the
store. The invariant carries pure facts, which the walk takes as hypotheses once per round. `loop8`
is the loop; `seq8` is one round's straight-line program with the facts in its precondition;
`loop8_noFacts` and `seq8_noFacts` are the same without facts.

What it measures: the walk's per-step costs (the normal form's simp context, the specification
tables, a fact extracted again at every step that keeps the precondition) and the cancellation of
eight atoms at every store. Its times are not gated.
-/

open Std.WP

namespace FVM.Tests.Core.Memory.VCGenBench

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.VCGen
  MemModel MProp

/-- Eight cells owned in full, each holding `v` (the existential stays outside the separating
conjunction: the normal form lifts it from an applied assertion only). -/
def own8 (v : Nat) : MP :=
  cellPt (0, 0) Perm.full v ∗ cellPt (0, 1) Perm.full v ∗ cellPt (0, 2) Perm.full v ∗
    cellPt (0, 3) Perm.full v ∗ cellPt (0, 4) Perm.full v ∗ cellPt (0, 5) Perm.full v ∗
    cellPt (0, 6) Perm.full v ∗ cellPt (0, 7) Perm.full v

attribute [lvcgen_unfold] own8

/-- A step that leaves the memory alone: the next counter. Irreducible: the walk takes it by its
specification. -/
@[irreducible] def next (k : Nat) : SemM TErr TM Unit Nat := pure (k + 1)

/-- `next` is the `wp` of `pure (k + 1)` (a per-step specification stated as the program it
runs). -/
@[lspec_pres] theorem next_wp (k : Nat) (Q : Nat → Assn TM Unit) (EP : EPost TErr TM Unit) :
    Triple (next k) (wp (pure (k + 1) : SemM TErr TM Unit Nat) Q EP) Q EP := by
  unfold next; exact ⟨fun _ _ _ h => h⟩

/-- Eight stores of `b`, one into each cell. -/
def stores8 (b : Nat) : SemM TErr TM Unit Unit :=
  op (.store (0, 0) b) >>= fun _ => op (.store (0, 1) b) >>= fun _ =>
  op (.store (0, 2) b) >>= fun _ => op (.store (0, 3) b) >>= fun _ =>
  op (.store (0, 4) b) >>= fun _ => op (.store (0, 5) b) >>= fun _ =>
  op (.store (0, 6) b) >>= fun _ => op (.store (0, 7) b)

/-- One round: eight counter steps, then the eight stores. -/
def body8 (k : Nat) : SemM TErr TM Unit Unit :=
  next k >>= fun a₁ => next a₁ >>= fun a₂ => next a₂ >>= fun a₃ => next a₃ >>= fun a₄ =>
  next a₄ >>= fun a₅ => next a₅ >>= fun a₆ => next a₆ >>= fun a₇ => next a₇ >>= fun a₈ =>
  stores8 a₈

/-- The loop's step: stop at zero, else a round and the counter down. -/
def round8 (k : Nat) : SemM TErr TM Unit (Nat ⊕ Unit) :=
  if k = 0 then pure (.inr ()) else body8 k >>= fun _ => pure (.inl (k - 1))

/-- **The loop**: eight cells owned throughout, facts in the invariant, total. -/
theorem loop8 (K k : Nat) (QE : QA) :
    LTriple L (FVM.iter round8 k) (fun _ _ _ r => K ≤ 100 ∧ k ≤ K ∧ own8 0 r)
      (fun _ _ _ _ r => K ≤ 100 ∧ ∃ v, own8 v r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => K ≤ 100 ∧ 0 < K + 1 ∧ ∃ v, own8 v r, fun k => k]

/-- **One round, straight line**: the facts in the precondition, eight steps that keep it, eight
stores. -/
theorem seq8 (K k : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (body8 k) (fun _ _ _ r => K ≤ 100 ∧ k ≤ K ∧ 0 < K + 1 ∧ own8 0 r)
      (fun _ _ _ _ r => ∃ v, own8 v r) QE D := by
  lvcgen

/-! The same without facts, to time against a walk that keeps the facts in the precondition: such
a walk proves these but not `loop8`, since it extracts the invariant's facts again at every `next`
(nine copies of each) and then does not take the first store by its specification. -/

/-- `loop8` without facts. -/
theorem loop8_noFacts (k : Nat) (QE : QA) :
    LTriple L (FVM.iter round8 k) (fun _ _ _ r => own8 0 r)
      (fun _ _ _ _ r => ∃ v, own8 v r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, own8 v r, fun k => k]

/-- `seq8` without facts. -/
theorem seq8_noFacts (k : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (body8 k) (fun _ _ _ r => own8 0 r) (fun _ _ _ _ r => ∃ v, own8 v r) QE D := by
  lvcgen

end FVM.Tests.Core.Memory.VCGenBench
