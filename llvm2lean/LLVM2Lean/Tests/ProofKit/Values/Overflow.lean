import LLVM2Lean.ProofKit.Values.Overflow

/-!
# Tests of `LLVM2Lean.ProofKit.Values.Overflow`

The flag of a checked multiply as a range condition and the exact product, at `i32` (the C `int`
of `__builtin_mul_overflow`) and on literals.
-/

namespace ProofKitTests.Values.Overflow

open ProofKit.Values

/-- No signed overflow: the product's signed value is the integer product. -/
example (a b : BitVec 32) (h : a.smulOverflow b = false) : (a * b).toInt = a.toInt * b.toInt :=
  BitVec.toInt_mul_of_not_smulOverflow (Bool.ne_true_of_eq_false h)

/-- The flag is clear iff the integer product lies in `[-2^31, 2^31)`. -/
example (a b : BitVec 32) :
    a.smulOverflow b = false ↔ -2 ^ 31 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < 2 ^ 31 :=
  smulOverflow_eq_false_iff a b

/-- On literals: `-46340 * 46341` fits, so its product is exact. -/
example : ((-46340#32) * 46341#32).toInt = -2147441940 := by
  rw [BitVec.toInt_mul_of_not_smulOverflow (by decide)]; decide

/-- Unsigned: no overflow of a sum, the sum is exact. -/
example (a b : BitVec 16) (h : a.uaddOverflow b = false) : (a + b).toNat = a.toNat + b.toNat :=
  BitVec.toNat_add_of_not_uaddOverflow (Bool.ne_true_of_eq_false h)

/-- Signed subtraction at width 1 (the edge `w - 1 = 0`). -/
example (a b : BitVec 1) (h : a.ssubOverflow b = false) : (a - b).toInt = a.toInt - b.toInt :=
  BitVec.toInt_sub_of_not_ssubOverflow (Bool.ne_true_of_eq_false h)

/-- A negated counter: no overflow away from `intMin`, and its value is `-k`. -/
example (k : BitVec 64) (hk : k ≠ BitVec.intMin 64) :
    (0#64).ssubOverflow k = false ∧ (0#64 - k).toInt = -k.toInt :=
  ⟨ssubOverflow_zero_left_eq_false hk, toInt_zero_sub_of_ne_intMin hk⟩

/-- The flag itself, by `simp`: set exactly at `intMin`. -/
example (k : BitVec 64) : (0#64).ssubOverflow k = decide (k = BitVec.intMin 64) := by simp

example : (0#64).ssubOverflow (BitVec.intMin 64) = true := by decide

end ProofKitTests.Values.Overflow
