/-!
# Values: an exact truncation (`trunc nuw nsw`) and its value

What a prover gets: when a `w`-bit value fits the narrower type (its value below `2^(b-1)`), the
truncation is exact: zero- or sign-extending it back gives the value (`trunc nuw`, `trunc nsw` do
not poison: `setWidth_setWidth_of_lt`, `signExtend_setWidth_of_lt`), and the truncated value has
the same `toNat` and `toInt` (`toNat_setWidth_of_lt`, `toInt_setWidth_of_lt`).
`setWidth_exact_cond_eq_false` says the truncation is exact both ways, as one Boolean that is
false: the poison condition of `trunc nuw nsw` in LLVM's normal form (`cast_trunc`, its flags
set), so a proof rewrites with it to show that the truncation is defined.
-/

namespace ProofKit.Values

variable {a : Nat} (b : Nat) {x : BitVec a}

/-- The truncation of a value below `2^b` keeps its unsigned value. -/
theorem toNat_setWidth_of_lt (h : x.toNat < 2 ^ b) : (x.setWidth b).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

/-- **`trunc nuw` is exact** on a value below `2^b`: zero-extending back gives it. -/
theorem setWidth_setWidth_of_lt (h : x.toNat < 2 ^ b) :
    (x.setWidth b).setWidth a = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_setWidth_of_lt b h, Nat.mod_eq_of_lt x.isLt]

/-- The truncation of a value below `2^(b-1)` keeps its signed value. -/
theorem toInt_setWidth_of_lt (hb : 0 < b) (hba : b ≤ a) (h : x.toNat < 2 ^ (b - 1)) :
    (x.setWidth b).toInt = x.toInt := by
  have hp : 2 ^ (b - 1) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have e1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_setWidth_of_lt b (by omega)]; omega),
    BitVec.toInt_eq_toNat_of_lt (by omega), toNat_setWidth_of_lt b (by omega)]

/-- **`trunc nsw` is exact** on a value below `2^(b-1)`: sign-extending back gives it. -/
theorem signExtend_setWidth_of_lt (hb : 0 < b) (hba : b ≤ a) (h : x.toNat < 2 ^ (b - 1)) :
    (x.setWidth b).signExtend a = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hba, toInt_setWidth_of_lt b hb hba h]

/-- **The truncation is exact both ways** on a value below `2^(b-1)`: neither extension back
differs from it (for LLVM, `trunc nuw nsw` does not poison). -/
theorem setWidth_exact_cond_eq_false (hb : 0 < b) (hba : b ≤ a) (h : x.toNat < 2 ^ (b - 1)) :
    ((x.setWidth b).setWidth a != x || (x.setWidth b).signExtend a != x) = false := by
  have h' : x.toNat < 2 ^ b :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  simp [setWidth_setWidth_of_lt b h', signExtend_setWidth_of_lt b hb hba h]

end ProofKit.Values
