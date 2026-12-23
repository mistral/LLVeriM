import LLVM2Lean.ProofKit.Arrays.Index

/-! Tests of `LLVM2Lean.ProofKit.Arrays.Index`: `sext` of a non-negative index. -/

open ProofKit.Arrays

example (x : BitVec 32) (hx : x.msb = false) : (x.signExtend 64).toNat = x.toNat :=
  toNat_signExtend x (by decide) hx
