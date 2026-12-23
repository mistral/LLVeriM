import FVM.Core.Choice.DecoderSpecs
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Choice.DecoderSpecs`

The specifications over the allowed values, on `SemM`:

* through `vcgen`, which finds the `@[spec]` lemmas of the decoders' commands (`chooseLe_spec`,
  `chooseBool_spec`, `chooseFin_spec`, `chooseBV_spec`, and `chooseGe_spec`, whose hypothesis
  `lo ≤ hi` `vcgen` leaves as a goal);
* directly: `decode_spec` at a concrete allowed set, with the landing property discharged;
  `chooseGe_spec`, `either_spec`, `chooseDef_spec`;
* completeness as triples (`decode_complete_wp`), for the boolean decoder;
* over an empty allowed set the precondition of the specification holds for every postcondition,
  here `False` (`empty_allowed_vacuous`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Choice.DecoderSpecs

open FVM

abbrev M := SemM Unit Ticks Unit

/-- A value chosen at most `hi`, for every answer of the internal oracle. -/
def atMost (hi : Nat) : M Nat := chooseLe .int hi

theorem atMost_le (hi : Nat) :
    ⦃ fun _ _ _ => True ⦄ atMost hi
    ⦃ fun m _ _ _ => m ≤ hi; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ := by
  vcgen [atMost]
  all_goals simp_all

/-- `chooseGe` lands in `[lo, hi]`. -/
example : ⦃ fun _ _ _ => True ⦄ (chooseGe .int 3 9 : M Nat)
    ⦃ fun m _ _ _ => 3 ≤ m ∧ m ≤ 9; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ :=
  ⟨fun o s h _ => (chooseGe_spec .int 3 9 (by decide) _ _).le_wp o s h (fun _ h1 h2 => ⟨h1, h2⟩)⟩

/-- `either`: both branches return a value less than 10, so the choice does. -/
example : ⦃ fun _ _ _ => True ⦄ (either .int (pure 3) (pure 4) : M Nat)
    ⦃ fun m _ _ _ => m < 10; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ := by
  have hx : ⦃ fun _ _ _ => True ⦄ (pure 3 : M Nat)
      ⦃ fun m _ _ _ => m < 10; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ := by
    vcgen; all_goals simp_all
  have hy : ⦃ fun _ _ _ => True ⦄ (pure 4 : M Nat)
      ⦃ fun m _ _ _ => m < 10; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ := by
    vcgen; all_goals simp_all
  exact ⟨fun o s h _ => (either_spec .int _ _ _ _ _ _ hx hy).le_wp o s h ⟨trivial, trivial⟩⟩

/-- A choice among definitions runs one of them: a specification that every definition meets
holds of the choice. -/
example : ⦃ fun _ _ _ => True ⦄ (chooseDef .int [pure 1, pure 2] (by simp) : M Nat)
    ⦃ fun m _ _ _ => 0 < m; (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) ⦄ := by
  refine ⟨fun o s h _ => (chooseDef_spec .int _ _ (fun _ _ _ => True) _ _ ?_).le_wp o s h trivial⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> (vcgen; all_goals simp_all)

/-- One definition makes a choice of its own: every definition still meets the specification. -/
example : ⦃ fun _ _ _ => True ⦄ (chooseDef .int [chooseLe .int 3, pure 2] (by simp) : M Nat)
    ⦃ fun m _ _ _ => m ≤ 3; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ := by
  refine ⟨fun o s h _ =>
    (chooseDef_spec .int _ _ (fun _ _ _ => True) _ _ ?_).le_wp o s h trivial⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> (vcgen; all_goals simp_all)

/-! ## `decode_spec` at a concrete allowed set -/

/-- Soundness: the decoder lands in `[4, 10]`, so a postcondition that holds of every value in it
holds of the decoded choice, at every oracle. -/
example : ⦃ fun _ _ _ => True ⦄ (decode .int (decGe 4 10) : M Nat)
    ⦃ fun m _ _ _ => 4 ≤ m ∧ m < 11; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ :=
  ⟨fun o s h _ => (decode_spec .int (decGe 4 10) (fun v => 4 ≤ v ∧ v ≤ 10)
    (fun n => decGe_range 4 10 n (by decide)) (fun m _ _ _ => 4 ≤ m ∧ m < 11) _).le_wp o s h
    fun _ hv => ⟨hv.1, by omega⟩⟩

/-! ## The other decoders' commands through `vcgen` -/

example : ⦃ fun _ _ _ => True ⦄
    (do let b ← chooseBool .int; pure (if b then 1 else 2) : M Nat)
    ⦃ fun m _ _ _ => 0 < m; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ := by
  vcgen
  all_goals split <;> decide

example : ⦃ fun _ _ _ => True ⦄ (chooseFin .int 3 (by decide) : M (Fin 3))
    ⦃ fun i _ _ _ => i.val < 3; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ := by
  vcgen
  all_goals simp_all

example : ⦃ fun _ _ _ => True ⦄ (chooseBV .int 4 : M (BitVec 4))
    ⦃ fun v _ _ _ => v.toNat < 16; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ := by
  vcgen
  all_goals exact BitVec.isLt _

/-- `chooseGe` through `vcgen`: its specification's hypothesis `lo ≤ hi` is left as a goal, which
`simp_all` closes. -/
example : ⦃ fun _ _ _ => True ⦄ (do let v ← chooseGe .int 3 9; pure (v + 1) : M Nat)
    ⦃ fun m _ _ _ => 4 ≤ m; (((fun _ _ _ => False), DivPost.total) :
      SemM.EPost Unit Ticks Unit) ⦄ := by
  vcgen
  all_goals simp_all
  all_goals omega

/-! ## Completeness, as triples -/

/-- `decode_complete_wp`: if a decoded boolean meets, at every oracle, a postcondition that reads
only the result, every boolean meets it (`decBool` is onto). -/
example (post : Bool → Ticks → List Unit → Prop)
    (hw : ∀ o, wp (decode .int decBool : M Bool) (fun a _ => post a)
      (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit Ticks Unit) o ({} : Ticks) []) :
    ∀ b, post b (HasTicks.bump ({} : Ticks) .int) [] :=
  fun b => decode_complete_wp .int decBool (fun _ => True) (fun b _ => decBool_surj b) post _
    ({} : Ticks) [] hw b trivial

/-! ## The empty allowed set -/

/-- Over the empty set the precondition of the specification holds for every postcondition, here
`False`; `allowed_nonempty` shows that a decoder never gives one. -/
example : ∀ v : Nat, (fun _ => False) v →
    (fun _ _ _ _ => False : Nat → SemM.Assn Ticks Unit) v Orc.zero (HasTicks.bump ({} : Ticks) .int)
      ([] : List Unit) :=
  empty_allowed_vacuous .int (fun _ : Nat => False) (fun _ h => h) (fun _ _ _ _ => False) Orc.zero
    ({} : Ticks) ([] : List Unit)

end FVM.Tests.Core.Choice.DecoderSpecs
