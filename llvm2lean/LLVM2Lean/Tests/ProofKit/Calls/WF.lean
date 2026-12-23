import LLVM2Lean.ProofKit.Calls.WF

/-!
# Tests of `LLVM2Lean.ProofKit.Calls.WF`

The Core's `rec_total` as the instance without ghost of `rec_total_wf_ghost`, a measure that is all
ghost, and `LexNat` on literal pairs.
-/

open Lean.Order Std.WP FVM ProofKit

namespace ProofKitTests.Calls.WF

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred] {C R : Type}

set_option linter.deprecated false in
/-- `rec_total` (a `Nat` measure on the call, the decrease in the assumed precondition) is the
instance `G := Unit`, `r := (· < ·)` of `rec_total_wf_ghost`. -/
example {f : C → m R} {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    (P : C → Pred) (Q : C → R → Pred) (μ : C → Nat) {E : EPred}
    (hbody : ∀ c, (∀ c', Triple (f c') (⌜μ c' < μ c⌝ ⊓ P c') (Q c') E) →
      Triple (F f c) (P c) (Q c) E) :
    ∀ c, Triple (f c) (P c) (Q c) E := fun c =>
  rec_total_wf_ghost (G := Unit) (r := (· < ·)) hunfold Nat.lt_wfRel.wf (fun c _ => μ c)
    (fun c _ => P c) (fun c _ => Q c)
    (fun c _ ih => hbody c fun c' => ⟨ofProp_meet_le_left fun hlt => (ih c' () hlt).le_wp⟩) c ()

/-- A measure that reads only the ghost: contracts indexed by a fuel `n`, each assuming those of
smaller fuel for every call. -/
example {f : C → m R} (P : C → Nat → Pred) (Q : C → Nat → R → Pred) {E : EPred}
    (h : ∀ c n, (∀ c' n', n' < n → Triple (f c') (P c' n') (Q c' n') E) →
      Triple (f c) (P c n) (Q c n) E) :
    ∀ c n, Triple (f c) (P c n) (Q c n) E :=
  triple_wf_ghost (r := (· < ·)) Nat.lt_wfRel.wf (fun _ n => n) P Q h

/-- A lexicographic measure on the call, through `LexNat.wf`. -/
example {f : Nat × Nat → m R} (P : Nat × Nat → Unit → Pred) (Q : Nat × Nat → Unit → R → Pred)
    {E : EPred}
    (h : ∀ c g, (∀ c' g', LexNat Prod.fst Prod.snd c' c → Triple (f c') (P c' g') (Q c' g') E) →
      Triple (f c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E :=
  triple_wf_ghost (LexNat.wf Prod.fst Prod.snd) (fun c _ => c) P Q h

end

example : LexNat Prod.fst Prod.snd (1, 5) (2, 0) := .inl (by decide)
example : LexNat Prod.fst Prod.snd (2, 0) (2, 1) := .inr ⟨rfl, by decide⟩
example : ¬ LexNat Prod.fst Prod.snd (2, 1) (2, 1) := by
  rintro (h | ⟨-, h⟩) <;> exact absurd h (by decide)
example : Prod.Lex (· < ·) (· < ·) (1, 5) (2, 0) ↔ 1 < 2 ∨ (1 = 2 ∧ 5 < 0) := lexNat_iff

end ProofKitTests.Calls.WF
