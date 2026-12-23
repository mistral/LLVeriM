/-!
# Array indices: sign extension

Bit-vector facts that array code meets at every index, free of any LLVM notion: Clang widens an
`int` index with `sext i32 → i64` before a `getelementptr`, which keeps its natural number on a
non-negative value (`toNat_signExtend`).

Lean core states the neighbouring facts; use them directly:
* `BitVec.toInt_signExtend_of_le`: sign extension keeps the signed value;
* `BitVec.toInt_eq_toNat_of_msb`: a non-negative value read signed is its natural number;
* `Int.toNat_of_nonneg`: a non-negative integer is the cast of its natural number (an element index
  computed as a signed sum `3 i + j`).

The signed value of Clang's negated index `sub nsw 0, %k` is
`ProofKit.Values.toInt_zero_sub_of_ne_intMin`.
-/

namespace ProofKit.Arrays

/-- **Sign extension of a non-negative value keeps its natural number.** -/
theorem toNat_signExtend {w v : Nat} (x : BitVec w) (h : w ≤ v) (hx : x.msb = false) :
    (x.signExtend v).toNat = x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hx, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))]

end ProofKit.Arrays
