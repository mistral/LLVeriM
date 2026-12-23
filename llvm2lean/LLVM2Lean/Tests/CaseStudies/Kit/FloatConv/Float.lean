import LLVM2Lean.IR.Value.Float.Basic

/-!
# Floating-point helpers

Lemmas the F6 proofs needed and the float library (`FVM.IEEEFloat`, `IR/Value/Float/Basic.lean`) does
not have.

* `truncQ`: a rational `±n/d` (the triple of `FVM.IEEEFloat.toRat?`) truncated toward zero.
* `shiftRight_mantissa`, `roundToInt_eq`: core's truncation of a finite float
  (`UnpackedFloat.roundToInt`) is the quotient `m·2^e / 2^-e`, with its sign.
* `fptoi_eq_toRat`: `FP.fptoi` (LLVM's `fptosi`/`fptoui`) through the rational value of its operand:
  `toRat?`'s value truncated, when it fits the integer type; `none` (poison) otherwise.
-/

namespace CaseStudies.Kit.FloatConv

open LLVM2Lean LLVM2Lean.IR Float.Model Float.Model.UnpackedFloat

/-- `±n/d` truncated toward zero, for the rational `(neg, n, d)` of `FVM.IEEEFloat.toRat?`. -/
def truncQ : Bool × Nat × Nat → Int
  | (ng, n, d) => if ng then -((n / d : Nat) : Int) else ((n / d : Nat) : Int)

/-- Shifting an extended mantissa right by `k` divides its mantissa by `2^k`. -/
theorem shiftRight_mantissa (em : ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => show (Nat.repeat ExtendedMantissa.shiftRightOne 0 em).mantissa = _; simp [Nat.repeat]
  | succ k ih =>
    show (ExtendedMantissa.shiftRightOne (em >>> k)).mantissa = _
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- **Core's truncation of a finite float** `(-1)^s · m · 2^e` is `⌊m · 2^e⌋` with the sign:
the quotient of `m · 2^max(e,0)` by `2^max(-e,0)`. -/
theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt s m e = s.apply ((m * 2 ^ e.toNat / 2 ^ (-e).toNat : Nat) : Int) := by
  unfold UnpackedFloat.roundToInt decreaseExponent shiftToExponent
  dsimp only
  rw [shiftRight_mantissa]
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, Int.sub_zero, Nat.shiftLeft_eq]
  rw [show (0 - (e - ((e.toNat : Nat) : Int))).toNat = (-e).toNat by omega]

/-- **`fptosi`/`fptoui` through the rational value**: the operand's value (`toRat?`) truncated
toward zero, when it fits the integer type; `none` (poison) for a NaN, an infinity, or a truncated
value out of range (`LangRef c46feed:13344-13346`, `:13381-13383`). -/
theorem fptoi_eq_toRat (signed : Bool) (w : Nat) (f : FTy) (x : BitVec f.width) :
    FP.fptoi signed w f x = match FVM.IEEEFloat.toRat? f.fmt (FP.core f x) with
      | some q =>
        if (if signed then -((2 : Int) ^ (w - 1)) ≤ truncQ q ∧ truncQ q < (2 : Int) ^ (w - 1)
          else 0 ≤ truncQ q ∧ truncQ q < (2 : Int) ^ w) then some (BitVec.ofInt w (truncQ q))
        else none
      | none => none := by
  rw [FP.fptoi_core]
  unfold FVM.IEEEFloat.toRat? FP.unpack
  rcases FVM.IEEEFloat.unpack f.fmt (FP.core f x) with s | _ | s | ⟨s, m, e, h⟩
  · rfl
  · rfl
  · have h1 : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    have h2 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    cases s <;> cases signed <;> simp [truncQ] <;> omega
  · dsimp only
    rw [roundToInt_eq]
    cases s <;> rfl

/-- `fptoi_eq_toRat` at `double`, stated on `BitVec 64` so that it rewrites the operand as the
`fptosi` spec leaves it (`rw` does not see `BitVec FTy.double.width` as `BitVec 64`). -/
theorem fptoi_double_eq (signed : Bool) (w : Nat) (x : BitVec 64) :
    FP.fptoi signed w .double x = match FVM.IEEEFloat.toRat? FTy.double.fmt (FP.core .double x) with
      | some q =>
        if (if signed then -((2 : Int) ^ (w - 1)) ≤ truncQ q ∧ truncQ q < (2 : Int) ^ (w - 1)
          else 0 ≤ truncQ q ∧ truncQ q < (2 : Int) ^ w) then some (BitVec.ofInt w (truncQ q))
        else none
      | none => none :=
  fptoi_eq_toRat signed w .double x

end CaseStudies.Kit.FloatConv
