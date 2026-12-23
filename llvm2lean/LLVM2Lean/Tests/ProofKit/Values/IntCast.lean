import LLVM2Lean.ProofKit.Values.IntCast

/-!
# Tests of `LLVM2Lean.ProofKit.Values.IntCast`

An exact `trunc nuw nsw i64 … to i32` on a value below `2^31`: no poison, same values.
-/

namespace ProofKitTests.Values.IntCast

open ProofKit.Values

example (k : BitVec 64) (h : k.toNat < 2 ^ 31) :
    ((k.setWidth 32).setWidth 64 != k || (k.setWidth 32).signExtend 64 != k) = false :=
  setWidth_exact_cond_eq_false 32 (by decide) (by decide) h

example (k : BitVec 64) (h : k.toNat < 2 ^ 31) : (k.setWidth 32).toInt = k.toInt :=
  toInt_setWidth_of_lt 32 (by decide) (by decide) h

example (k : BitVec 64) (h : k.toNat < 2 ^ 32) : (k.setWidth 32).toNat = k.toNat :=
  toNat_setWidth_of_lt 32 h

/-- On a literal that does not fit, the condition is true (`trunc nsw` poisons `2^31`). -/
example : (((0x80000000#64).setWidth 32).setWidth 64 != 0x80000000#64 ||
    ((0x80000000#64).setWidth 32).signExtend 64 != 0x80000000#64) = true := by decide

end ProofKitTests.Values.IntCast
