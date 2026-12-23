import FVM.Libraries.IEEEFloat.Convert

/-!
# Agreement with Lean core at `rne`

Lean core's model rounds to nearest, ties to even (`UnpackedFloat.add` …). At `rne` this
library's rounding (`roundAcc`, `round`, `normalize`), arithmetic (`addU`, `subU`, `mulU`, `divU`,
`fmaU`, `sqrtU`) and conversions between formats (`convertU`, against Lean's `round`, since Lean has
none) and from an integer (`ofInt`) agree with Lean's: the same NaN-ness and the same encoding
(`Agree`), not always the same `UnpackedFloat`. Comparison is Lean's by definition (`compare`). The
other operations (minimum and maximum, conversion to an integral value or to an integer) have no
agreement theorem; rounding toward zero to an integer is Lean's truncation (`roundToInteger_rtz`).

Overflow is decided on the value rounded as though the exponent range were unbounded (IEEE
754-2019 §7.4), so a value just above the largest finite one can round down to it under the modes
to nearest, and is then no overflow. When the rounded value is beyond the largest finite magnitude,
Lean leaves it finite, for `pack` to encode as an infinity, and the library returns the infinity
itself: hence agreement on the encoding.

**Credits.** The reference is Lean core's `Float.Model`, which rounds to nearest, ties to even
(docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy ExtendedMantissa decreaseExponent
  shiftToTargetExponent roundWithAccuracy divCore sqrtCore)

/-- Two values agree in `fmt`: both NaNs or neither, and the same encoding. -/
def Agree (fmt : Format) (u v : UnpackedFloat) : Prop :=
  u.isNaN = v.isNaN ∧ pack fmt u = pack fmt v

namespace Agree

variable {fmt : Format} {u v w : UnpackedFloat}

theorem refl (fmt : Format) (u : UnpackedFloat) : Agree fmt u u := ⟨rfl, rfl⟩

theorem symm (h : Agree fmt u v) : Agree fmt v u := ⟨h.1.symm, h.2.symm⟩

theorem trans (h₁ : Agree fmt u v) (h₂ : Agree fmt v w) : Agree fmt u w :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

end Agree

/-- At `rne` the increment is Lean's. -/
theorem rne_increment (s : Sign) (m : Nat) (acc : Accuracy) :
    m + (if roundsUp .rne s m acc then 1 else 0) = acc.roundToNearestEven m := by
  cases acc with
  | exact => simp [roundsUp, Accuracy.roundToNearestEven]
  | inexact o =>
    cases o <;> simp [roundsUp, Accuracy.roundToNearestEven] <;> (try split) <;> omega

theorem roundAcc_rne (fmt : Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy)
    (tiny : Unit → Bool) :
    Agree fmt (roundAcc fmt .rne s m e acc tiny).1 (roundWithAccuracy fmt s m e acc) := by
  unfold roundAcc roundWithAccuracy ExtendedMantissa.roundedMantissa
  generalize shiftToTargetExponent fmt m e acc = p₁
  obtain ⟨em₁, e₁⟩ := p₁
  dsimp only
  rw [rne_increment]
  generalize shiftToTargetExponent fmt (em₁.accuracy.roundToNearestEven em₁.mantissa) e₁ .exact = p₂
  obtain ⟨em₂, e₂⟩ := p₂
  dsimp only
  split
  · exact Agree.refl _ _
  · split
    · rename_i hz ho
      refine ⟨by cases s <;> rfl, ?_⟩
      simp only [overflows, decide_eq_true_eq] at ho
      cases s <;> simp only [overflowValue, pack, UnpackedFloat.pack, ho, ite_true]
    · exact Agree.refl _ _

theorem round_rne (cfg : Config) (fmt : Format) (s : Sign) (m : Nat) (e : Int) :
    Agree fmt (round cfg fmt .rne s m e).1 (UnpackedFloat.round fmt s m e) := by
  unfold round UnpackedFloat.round
  dsimp only
  generalize decreaseExponent m e _ = p
  obtain ⟨m', e'⟩ := p
  exact roundAcc_rne ..

theorem normalize_rne (cfg : Config) (fmt : Format) (mant e : Int) (zs : Sign) :
    Agree fmt (normalize cfg fmt .rne mant e zs).1 (UnpackedFloat.normalize fmt mant e zs) := by
  unfold normalize UnpackedFloat.normalize
  generalize Ord.compare mant 0 = c
  cases c
  · exact round_rne ..
  · exact Agree.refl _ _
  · exact round_rne ..

/-! ## The operations -/

section Ops

variable (cfg : Config) (fmt : Format)

theorem addU_rne (a b : UnpackedFloat) :
    Agree fmt (addU cfg fmt .rne a b).1 (UnpackedFloat.add fmt a b) := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (unfold addU UnpackedFloat.add; dsimp only
       generalize decreaseExponent m₁ e₁ (min e₁ e₂) = p₁; obtain ⟨n₁, _⟩ := p₁
       generalize decreaseExponent m₂ e₂ (min e₁ e₂) = p₂; obtain ⟨n₂, _⟩ := p₂
       exact normalize_rne ..)
    | exact Agree.refl _ _

theorem subU_rne (a b : UnpackedFloat) :
    Agree fmt (subU cfg fmt .rne a b).1 (UnpackedFloat.sub fmt a b) := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (unfold subU UnpackedFloat.sub; dsimp only
       generalize decreaseExponent m₁ e₁ (min e₁ e₂) = p₁; obtain ⟨n₁, _⟩ := p₁
       generalize decreaseExponent m₂ e₂ (min e₁ e₂) = p₂; obtain ⟨n₂, _⟩ := p₂
       exact normalize_rne ..)
    | exact Agree.refl _ _

theorem mulU_rne (a b : UnpackedFloat) :
    Agree fmt (mulU cfg fmt .rne a b).1 (UnpackedFloat.mul fmt a b) := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (unfold mulU UnpackedFloat.mul; exact roundAcc_rne fmt (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact _)
    | exact Agree.refl _ _

theorem divU_rne (a b : UnpackedFloat) :
    Agree fmt (divU cfg fmt .rne a b).1 (UnpackedFloat.div fmt a b) := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (unfold divU UnpackedFloat.div; dsimp only
       generalize divCore fmt m₁ e₁ m₂ e₂ = p; obtain ⟨m, e, acc⟩ := p
       exact roundAcc_rne ..)
    | exact Agree.refl _ _

theorem fmaU_rne (a b c : UnpackedFloat) :
    Agree fmt (fmaU cfg fmt .rne a b c).1 (UnpackedFloat.fma fmt a b c) := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    rcases c with s₃ | _ | s₃ | ⟨s₃, m₃, e₃, h₃⟩ <;>
    first
    | (unfold fmaU UnpackedFloat.fma; dsimp only
       generalize decreaseExponent (m₁ * m₂) (e₁ + e₂) (min (e₁ + e₂) e₃) = p₁; obtain ⟨n₁, _⟩ := p₁
       generalize decreaseExponent m₃ e₃ (min (e₁ + e₂) e₃) = p₂; obtain ⟨n₂, _⟩ := p₂
       exact normalize_rne ..)
    | (unfold fmaU UnpackedFloat.fma
       exact roundAcc_rne fmt (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact _)
    | exact Agree.refl _ _

theorem sqrtU_rne (a : UnpackedFloat) :
    Agree fmt (sqrtU cfg fmt .rne a).1 (UnpackedFloat.sqrt fmt a) := by
  rcases a with s | _ | s | ⟨s, m, e, h⟩
  · cases s <;> exact Agree.refl _ _
  · exact Agree.refl _ _
  · exact Agree.refl _ _
  · cases s
    · exact Agree.refl _ _
    · unfold sqrtU UnpackedFloat.sqrt; dsimp only
      generalize sqrtCore fmt m e = p; obtain ⟨r, t, acc⟩ := p
      exact roundAcc_rne ..

theorem convertU_rne (a : UnpackedFloat) :
    Agree fmt (convertU cfg fmt .rne a).1
      (match a with
        | .finite s m e _ => UnpackedFloat.round fmt s m e
        | u => u) := by
  rcases a with s | _ | s | ⟨s, m, e, h⟩
  · exact Agree.refl _ _
  · exact Agree.refl _ _
  · exact Agree.refl _ _
  · exact round_rne ..

theorem ofInt_rne (n : Int) : Agree fmt (ofInt cfg fmt .rne n).val (UnpackedFloat.ofInt fmt n) :=
  normalize_rne ..

end Ops

theorem roundsUp_rtz (s : Sign) (m : Nat) (acc : Accuracy) : roundsUp .rtz s m acc = false := by
  cases acc <;> rfl

/-- Rounding toward zero to an integer is Lean's truncation. -/
theorem roundToInteger_rtz (s : Sign) (m : Nat) (e : Int) :
    (roundToInteger .rtz s m e).1 = UnpackedFloat.roundToInt s m e := by
  simp [roundToInteger, UnpackedFloat.roundToInt, roundsUp_rtz]

end FVM.IEEEFloat
