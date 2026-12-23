import LLVM2Lean.ProofKit.Perf.Profile
import LLVM2Lean.ProofKit.Perf.NegLit

/-! Tests of `LLVM2Lean.ProofKit.Perf.Profile`: both commands run on small declarations and report. -/

open ProofKit.Perf

theorem perfTest_dec (j : BitVec 64) (h : 0 < j.toNat) :
    (j + 18446744073709551615#64).toNat = j.toNat - 1 := by
  rw [show j + 18446744073709551615#64 = j - 1#64 by bv_omega, toNat_sub_one j h]

/-- A proof whose term casts along a definitional unfolding, so the walker has a conversion. -/
theorem perfTest_cast (xs : List Nat) (h : xs.length = 2) : (xs ++ []).length = 2 :=
  (List.append_nil xs).symm ▸ h

/-! Errors and warnings would fail these; the reports themselves are infos. -/

#guard_msgs (drop info) in
#term_stats perfTest_dec

#guard_msgs (drop info) in
#kernel_conversions perfTest_dec

#guard_msgs (drop info) in
#kernel_conversions perfTest_cast 0
