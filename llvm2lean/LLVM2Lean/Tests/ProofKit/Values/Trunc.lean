import LLVM2Lean.ProofKit.Values.Trunc

/-!
# Tests of `LLVM2Lean.ProofKit.Values.Trunc`

`FitsTrunc` decided on literals, and its link to the range of `truncQ`.
-/

namespace ProofKitTests.Values.Trunc

open ProofKit.Values

/-- `-2147483648.9 = -21474836489/10` truncates to `INT_MIN`: it fits `i32`. -/
example : FitsTrunc true 32 (true, 21474836489, 10) := by decide

/-- `2^31` does not fit `i32`. -/
example : ¬ FitsTrunc true 32 (false, 2 ^ 31, 1) := by decide

/-- `-0.75` truncates to `0`: it fits `u32`. -/
example : FitsTrunc false 32 (true, 3, 4) := by decide

example : truncQ (true, 21474836489, 10) = -2147483648 := by decide

/-- The range form, from the literal form. -/
example (ng : Bool) (n d : Nat) (hd : 0 < d) (h : FitsTrunc true 8 (ng, n, d)) :
    -128 ≤ truncQ (ng, n, d) ∧ truncQ (ng, n, d) < 128 :=
  (truncQ_fits_iff true 8 hd).2 h

end ProofKitTests.Values.Trunc
