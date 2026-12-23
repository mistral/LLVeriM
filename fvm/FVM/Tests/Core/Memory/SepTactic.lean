import FVM.Core.Memory.SepTactic

/-!
# Tests for `FVM.Core.Memory.SepTactic`

On abstract assertions over resources of the toy's shape:

* `sep_frame` rearranges, cancels atoms up to definitional equality, instantiates an assertion
  left open and the witness of an atom, uses entailment lemmas (several atoms on either side) and
  equations with hypotheses, and returns the leftover;
* `sep_frame` fails, with its message, when no hypothesis is about the goal's resource;
* `sep_norm` hoists pure facts and existentials, distributes a disjunction, and drops `emp`;
* `sep_elim` splits hypotheses, a disjunction into one goal per case, and extracts a fact beside a
  resource; `elimCore` skips the hypotheses a walk took apart before (its `isOld`);
* `sep_entail` proves the entailments a consequence rule leaves, with a disjunction to choose and
  pure side goals.
-/

namespace FVM.Tests.Core.Memory.SepTactic

open FVM.Memory MProp

abbrev R := Res Nat (Nat × Nat) Nat Nat
abbrev MP := MProp Nat (Nat × Nat) Nat Nat

variable (A B C D E : MP) (r : R)

example (h : (A ∗ B ∗ C) r) : ((C ∗ A) ∗ B) r := by sep_frame
example (h : (A ∗ (B ∗ emp) ∗ C) r) : (C ∗ emp ∗ B ∗ A) r := by sep_frame h
example (h : A r) : A r := by sep_frame

/-- An assertion left open takes the leftover. -/
example (h : (A ∗ B ∗ C) r) : ∃ F : MP, (B ∗ F) r ∧ F = (A ∗ C) := by
  apply Exists.intro; constructor
  · sep_frame
  · rfl

/-- A leftover entailment is returned. -/
example (hBC : ∀ r, B r → C r) (h : (A ∗ B) r) : (C ∗ A) r := by
  sep_frame
  exact hBC

/-- An entailment lemma turns an atom into another. -/
example (hBC : ∀ r, B r → C r) (h : (A ∗ B ∗ D) r) : (D ∗ C ∗ A) r := by
  sep_frame using hBC

/-- A lemma whose premise takes two atoms. -/
example (hBC : ∀ r, (B ∗ C) r → D r) (h : (A ∗ C ∗ E ∗ B) r) : (E ∗ D ∗ A) r := by
  sep_frame using hBC

/-- A lemma whose conclusion takes two atoms, one whose premise and conclusion both do. -/
example (hAB : ∀ r, A r → (B ∗ C) r) (h : (A ∗ D) r) : (C ∗ D ∗ B) r := by
  sep_frame using hAB
example (hAB : ∀ r, (A ∗ E) r → (B ∗ C) r) (h : (E ∗ D ∗ A) r) : (C ∗ D ∗ B) r := by
  sep_frame using hAB

/-- An equation with a hypothesis, from the context, either way. -/
example (n : Nat) (hn : 0 < n) (P : Nat → MP) (e : ∀ m, 0 < m → P m = B) (h : (A ∗ P n) r) :
    (B ∗ A) r := by
  sep_frame using e

/-- A witness of an atom is found by unification. -/
example (P : Nat → MP) (h : (A ∗ P 3) r) : ∃ n, (P n ∗ A) r := by
  apply Exists.intro; sep_frame

/-- Pure facts and existentials come out. -/
example (φ : Prop) (P : Nat → MP) (h : ((fun r => φ ∧ A r) ∗ (fun r => ∃ n, P n r) ∗ emp) r) :
    φ ∧ ∃ n, (A ∗ P n) r := by
  sep_norm at h
  exact h

/-- A disjunction beside a resource is distributed over the separating conjunction. -/
example (h : ((fun r => A r ∨ B r) ∗ C) r) : (A ∗ C) r ∨ (B ∗ C) r := by
  sep_norm at h
  exact h

/-- A disjunction among the hypotheses splits into one goal per case. -/
example (h : A r ∨ B r) (hA : A r → C r) (hB : B r → C r) : C r := by
  sep_elim
  · exact hA ‹A r›
  · exact hB ‹B r›

-- `sep_frame` fails when no hypothesis is about the goal's resource.
/-- error: sep_frame: no hypothesis frames the goal -/
#guard_msgs in
example (r' : R) (h : A r') : A r := by sep_frame

/-- A fact beside a resource is extracted. -/
example (φ : Prop) (h : (A ∗ fun _ => φ) r) : φ := by
  sep_elim; assumption

open Lean Meta Elab Tactic in
/-- **A hypothesis taken apart before is skipped** (`elimCore`'s `isOld`): `h₁` stays whole, under
its name, while `h₂` is split. -/
example (p q : Prop) (h₁ : p ∧ q) (h₂ : q ∧ p) : (p ∧ q) ∧ p := by
  run_tac do
    let g ← getMainGoal
    let old ← g.withContext do return (← getLocalDeclFromUserName `h₁).fvarId
    replaceMainGoal (← SepTactic.elimCore g (· == old))
  exact ⟨h₁, ‹p›⟩

/-- An entailment with a disjunction, pure facts and a lemma. -/
example (hBC : ∀ r, B r → C r) :
    ∀ (n : Nat) (r : R), (n = 2 ∧ (A ∗ B) r) → (n = 3 ∧ D r) ∨ (0 < n ∧ (C ∗ A) r) := by
  sep_entail using hBC

/-- Several hypotheses' pure parts. -/
example (φ : Nat → Prop) :
    ∀ (n : Nat) (r : R), ((fun r => φ n ∧ A r) ∗ (fun r => n < 4 ∧ B r)) r →
      (B ∗ fun r => (n < 5 ∧ φ n) ∧ A r) r := by
  sep_entail

/-- A witness is fixed by the equation that defines it, not by the first fact it fits: `i < n`
would give `j := i`, and `j = i + 1` would be left. -/
example : ∀ (i n : Nat) (r : R), (i + 1 < n ∧ i < n ∧ A r) → ∃ j, j < n ∧ j = i + 1 ∧ A r := by
  sep_entail

/-- A value the entailment cannot compute (behind an irreducible definition). -/
@[irreducible] def nextOf (i : Nat) : Option Nat := some (i + 1)

theorem nextOf_eq (i : Nat) : nextOf i = some (i + 1) := by unfold nextOf; rfl

/-- A witness its equation does not fix (`nextOf i` does not reduce) is not fixed by a fact it
fits (`i < n` would give `j := i`): the existential is left, over the leaves that mention it, and
the resource beside it is cancelled. -/
example : ∀ (i n : Nat) (r : R), (i + 1 < n ∧ i < n ∧ A r) →
    ∃ j, j < n ∧ nextOf i = some j ∧ A r := by
  sep_entail
  exact ⟨i + 1, ‹i + 1 < n›, nextOf_eq i⟩

end FVM.Tests.Core.Memory.SepTactic
