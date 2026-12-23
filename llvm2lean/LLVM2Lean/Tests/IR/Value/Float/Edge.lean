import LLVM2Lean.IR.Value.Float

/-!
# Floating-point values: edge cases per format

Hand-picked cases for `LLVM2Lean.IR.Value.Float`: signed zeros, infinities, NaNs (quiet, signalling,
payloads, the candidate lists under both `NanDefault`s), subnormals, overflow, ties to even, `frem`
signs, conversion bounds and the class mask. Expected bits were cross-checked with LLVM 23.1.3's
`APFloat` (`apf.cpp`). The reference tables (`Ref/`) are the bulk of the evidence.
-/

namespace LLVM2Lean.Tests.IR.Value.Float.Edge

open LLVM2Lean.IR LLVM2Lean.IR.FP

def H (n : Nat) : BitVec FTy.half.width := BitVec.ofNat _ n
def B (n : Nat) : BitVec FTy.bfloat.width := BitVec.ofNat _ n
def S (n : Nat) : BitVec FTy.float.width := BitVec.ofNat _ n
def D (n : Nat) : BitVec FTy.double.width := BitVec.ofNat _ n
def Q (n : Nat) : BitVec FTy.fp128.width := BitVec.ofNat _ n

def bin (op : FBinOp) (f : FTy) (x y : BitVec f.width) : Res f.width := op.bits .preferred f x y

/-! ## Formats and the preferred NaN -/

#guard preferredNaN .half == H 0x7E00
#guard preferredNaN .bfloat == B 0x7FC0
#guard preferredNaN .float == S 0x7FC00000
#guard preferredNaN .double == D 0x7FF8000000000000
#guard preferredNaN .fp128 == Q 0x7FFF8000000000000000000000000000
#guard [FTy.half, .bfloat, .float, .double, .fp128].all (·.arith) && !FTy.x86_fp80.arith

/-! ## Signed zeros -/

#guard bin .fadd .half (H 0x8000) (H 0x8000) == .bits (H 0x8000)      -- −0 + −0 = −0
#guard bin .fadd .half (H 0x8000) (H 0x0000) == .bits (H 0x0000)      -- −0 + +0 = +0
#guard bin .fsub .double (D 0x3FF0000000000000) (D 0x3FF0000000000000) == .bits (D 0)  -- x − x = +0
#guard bin .fmul .float (S 0x80000000) (S 0x3F800000) == .bits (S 0x80000000)  -- −0 · 1 = −0
#guard bin .fdiv .double (D 0x3FF0000000000000) (D 0x8000000000000000) ==
  .bits (D 0xFFF0000000000000)                                          -- 1 / −0 = −∞
#guard FCmpPred.bits .oeq .half (H 0x8000) (H 0x0000)                   -- −0 = +0
#guard !FCmpPred.bits .olt .half (H 0x8000) (H 0x0000)

/-! ## Infinities and invalid operations -/

#guard bin .fadd .bfloat (B 0x7F80) (B 0x7F80) == .bits (B 0x7F80)
#guard (bin .fsub .bfloat (B 0x7F80) (B 0x7F80)).isNaN                  -- ∞ − ∞
#guard (bin .fmul .fp128 (Q 0) (Q 0x7FFF0000000000000000000000000000)).isNaN   -- 0 · ∞
#guard (bin .fdiv .float (S 0) (S 0)).isNaN                             -- 0 / 0
#guard (bin .frem .double (D 0x7FF0000000000000) (D 0x3FF0000000000000)).isNaN  -- ∞ rem 1
#guard (bin .frem .double (D 0x3FF0000000000000) (D 0)).isNaN           -- 1 rem 0
-- Without NaN operands a NaN result has the two preferred NaNs only.
#guard (bin .fsub .double (D 0x7FF0000000000000) (D 0x7FF0000000000000)).cands ==
  [D 0x7FF8000000000000, D 0xFFF8000000000000]

/-! ## NaN operands -/

-- A signalling NaN operand: the preferred NaNs, the quieted payload and the unchanged one, both
-- signs; index 0 under `propagate` is APFloat's: the operand quieted, its sign kept.
#guard (bin .fadd .half (H 0xFC01) (H 0x3C00)).cands.length == 6
#guard (FBinOp.bits .fadd .propagate .half (H 0xFC01) (H 0x3C00)).dflt == H 0xFE01
#guard [H 0x7E00, H 0xFE00, H 0x7E01, H 0xFE01, H 0x7C01, H 0xFC01].all
  ((bin .fadd .half (H 0xFC01) (H 0x3C00)).cands.contains ·)
-- Two NaN operands: APFloat propagates the first.
#guard (FBinOp.bits .fmul .propagate .float (S 0x7FA00001) (S 0xFFC00002)).dflt == S 0x7FE00001
#guard (FBinOp.bits .fmul .propagate .float (S 0x3F800000) (S 0xFFC00002)).dflt == S 0xFFC00002
-- A quiet NaN operand gives no signalling candidate.
#guard (bin .fdiv .double (D 0x7FF8000000000001) (D 0x4000000000000000)).cands.all
  (!isSNaN .double ·)
-- `fma(0, ∞, NaN)`: APFloat returns the preferred NaN, not the addend's.
#guard (fma .propagate .double (D 0) (D 0x7FF0000000000000) (D 0x7FF8000000000005)).dflt ==
  D 0x7FF8000000000000
#guard (fma .preferred .double (D 0) (D 0x7FF0000000000000) (D 0x7FF8000000000005)).cands.contains
  (D 0x7FF8000000000005)
-- Exact lists with several NaN operands (LangRef's set, `LangRef c46feed:4373-4388`, in
-- `nanCands`' order): each sign of the preferred NaN, then of each NaN operand quieted and
-- unchanged, a repeat dropped; no payload that no operand has (an OR of the payloads, say).
-- A signalling NaN (payload 0x200001) and a quiet one (payload 2):
#guard (bin .fmul .float (S 0x7FA00001) (S 0xFFC00002)).cands ==
  [S 0x7FC00000, S 0xFFC00000, S 0x7FE00001, S 0xFFE00001, S 0x7FA00001, S 0xFFA00001,
    S 0x7FC00002, S 0xFFC00002]
#guard (FBinOp.bits .fmul .propagate .float (S 0x7FA00001) (S 0xFFC00002)).cands.isPerm
  (bin .fmul .float (S 0x7FA00001) (S 0xFFC00002)).cands
-- Three NaN operands, payloads 1 (signalling), 2 (quiet) and 4 (signalling):
#guard (fma .preferred .half (H 0x7C01) (H 0xFE02) (H 0xFC04)).cands ==
  [H 0x7E00, H 0xFE00, H 0x7E01, H 0xFE01, H 0x7C01, H 0xFC01, H 0x7E02, H 0xFE02, H 0x7E04,
    H 0xFE04, H 0x7C04, H 0xFC04]
#guard (fma .propagate .half (H 0x7C01) (H 0xFE02) (H 0xFC04)).dflt == H 0x7E01
#guard (fma .propagate .half (H 0x7C01) (H 0xFE02) (H 0xFC04)).cands.isPerm
  (fma .preferred .half (H 0x7C01) (H 0xFE02) (H 0xFC04)).cands
-- `fneg`, `fabs`, `copysign` touch the sign only, NaNs included.
#guard fneg (H 0x7C01) == H 0xFC01
#guard fabs (D 0xFFF0000000000001) == D 0x7FF0000000000001
#guard copysign (S 0x7FA00001) (S 0x80000000) == S 0xFFA00001
#guard fneg (fneg (Q 0x7FFF0000000000000000000000000001)) == Q 0x7FFF0000000000000000000000000001

/-! ## Subnormals, overflow, ties to even -/

#guard bin .fadd .half (H 0x7BFF) (H 0x4C00) == .bits (H 0x7C00)   -- 65504 + 16: tie, to ∞
#guard bin .fadd .half (H 0x7BFF) (H 0x4BFF) == .bits (H 0x7BFF)   -- 65504 + 15.99
#guard bin .fmul .half (H 0x0001) (H 0x3800) == .bits (H 0x0000)   -- min subnormal / 2: tie, to 0
#guard bin .fmul .half (H 0x0003) (H 0x3800) == .bits (H 0x0002)   -- 1.5 · min subnormal: to 2
#guard bin .fadd .bfloat (B 0x3F80) (B 0x3B80) == .bits (B 0x3F80) -- 1 + ulp/2: tie, to 1
#guard bin .fadd .bfloat (B 0x3F80) (B 0x3BC0) == .bits (B 0x3F81) -- 1 + 3/4 ulp
#guard bin .fmul .float (S 0x7F7FFFFF) (S 0x40000000) == .bits (S 0x7F800000)  -- max · 2 = ∞
#guard bin .fadd .double (D 0x4340000000000000) (D 0x3FF0000000000000) ==
  .bits (D 0x4340000000000000)                                        -- 2^53 + 1 = 2^53
-- 1 + 2 = 3
#guard bin .fadd .fp128 (Q 0x3FFF0000000000000000000000000000)
    (Q 0x40000000000000000000000000000000) == .bits (Q 0x40008000000000000000000000000000)
#guard bin .fadd .double (D 0x3FB999999999999A) (D 0x3FC999999999999A) ==
  .bits (D 0x3FD3333333333334)                                        -- 0.1 + 0.2

/-! ## `fma`: one rounding -/

-- (1 + 2^-52)(1 − 2^-53) − 1 = 2^-53 − 2^-105 fused; the unfused product rounds to 1, giving 0.
#guard fma .preferred .double (D 0x3FF0000000000001) (D 0x3FEFFFFFFFFFFFFF) (D 0xBFF0000000000000)
  == .bits (D 0x3C9FFFFFFFFFFFFE)
#guard bin .fmul .double (D 0x3FF0000000000001) (D 0x3FEFFFFFFFFFFFFF) ==
  .bits (D 0x3FF0000000000000)

/-! ## `frem`: the sign of the dividend -/

#guard bin .frem .half (H 0xC580) (H 0x4000) == .bits (H 0xBE00)   -- −5.5 rem 2 = −1.5
#guard bin .frem .half (H 0x4500) (H 0xC200) == .bits (H 0x4000)   -- 5 rem −3 = 2
#guard bin .frem .half (H 0xC400) (H 0x4000) == .bits (H 0x8000)   -- −4 rem 2 = −0
#guard bin .frem .double (D 0xC016000000000000) (D 0x7FF0000000000000) ==
  .bits (D 0xC016000000000000)                                        -- x rem ∞ = x
#guard bin .frem .float (S 0x80000000) (S 0x3F800000) == .bits (S 0x80000000)  -- −0 rem 1

/-! ## `fcmp` -/

#guard FCmpPred.bits .ueq .double (D 0x7FF8000000000000) (D 0x7FF8000000000000)
#guard !FCmpPred.bits .oeq .double (D 0x7FF8000000000000) (D 0x7FF8000000000000)
#guard FCmpPred.bits .uno .half (H 0x7C01) (H 0x3C00) && !FCmpPred.bits .ord .half (H 0x7C01) (H 0)
#guard FCmpPred.bits .ogt .float (S 0x7F800000) (S 0x7F7FFFFF)
#guard FCmpPred.bits .one .bfloat (B 0x3F80) (B 0xBF80) &&
  !FCmpPred.bits .one .bfloat (B 0) (B 0x8000)
#guard FCmpPred.bits .olt .fp128 (Q 0x80000000000000000000000000000001) (Q 1)  -- −min < +min
#guard FCmpPred.bits .true .double (D 0x7FF8000000000000) (D 0) &&
  !FCmpPred.bits .false .double (D 0) (D 0)

/-! ## Conversions -/

#guard fpcast .preferred .double .float (D 0x3FB999999999999A) == .bits (S 0x3DCCCCCD)
#guard fpcast .preferred .double .fp128 (D 0x3FB999999999999A) ==
  .bits (Q 0x3FFB999999999999A000000000000000)                       -- exact
#guard fpcast .preferred .double .half (D 0x40F0000000000000) == .bits (H 0x7C00)  -- 65536: ∞
#guard fpcast .preferred .double .half (D 0x3E70000000000000) == .bits (H 0x0001)  -- 2^-24
#guard fpcast .preferred .double .half (D 0x3E60000000000000) == .bits (H 0x0000)  -- 2^-25: tie
#guard fpcast .preferred .fp128 .double (Q 0x3FFF0000000000000800000000000000) ==
  .bits (D 0x3FF0000000000000)                                        -- tie, to even (down)
#guard fpcast .preferred .fp128 .double (Q 0x3FFF0000000000001800000000000000) ==
  .bits (D 0x3FF0000000000002)                                        -- tie, to even (up)
-- A NaN keeps its payload at the top: widening appends zeros, narrowing drops low bits.
#guard (fpcast .propagate .half .double (H 0x7C01)).dflt == D 0x7FF8040000000000
#guard (fpcast .preferred .half .double (H 0x7C01)).cands.contains (D 0x7FF0040000000000)
-- `fpext` of a signalling NaN (payload 0x123): its payload at the top of `double`'s, quieted or
-- not, either sign, and the preferred NaNs; nothing else.
#guard (fpcast .preferred .half .double (H 0xFD23)).cands ==
  [D 0x7FF8000000000000, D 0xFFF8000000000000, D 0x7FFC8C0000000000, D 0xFFFC8C0000000000,
    D 0x7FF48C0000000000, D 0xFFF48C0000000000]
#guard (fpcast .propagate .half .double (H 0xFD23)).dflt == D 0xFFFC8C0000000000
-- A signalling NaN whose payload truncates to zero has no unchanged candidate; APFloat returns the
-- preferred NaN with its sign.
#guard (fpcast .preferred .double .half (D 0xFFF0000000000001)).cands == [H 0x7E00, H 0xFE00]
#guard (fpcast .propagate .double .half (D 0xFFF0000000000001)).dflt == H 0xFE00
-- fptosi / fptoui: truncation toward zero; NaN, ∞ and out of range are poison.
#guard fptoi true 32 .double (D 0xC016000000000000) == some (BitVec.ofInt 32 (-5))
#guard fptoi true 32 .double (D 0x41E0000000000000) == none          -- 2^31
#guard fptoi true 32 .double (D 0xC1E0000000000000) == some (BitVec.ofInt 32 (-2147483648))
#guard fptoi true 32 .double (D 0xC1E0000000200000) == none          -- −2^31 − 1
#guard fptoi false 8 .float (S 0x437FF000) == some 255                -- 255.94
#guard fptoi false 8 .float (S 0x43800000) == none                    -- 256
#guard fptoi false 8 .double (D 0xBFECCCCCCCCCCCCD) == some 0         -- −0.9
#guard fptoi false 8 .double (D 0xBFF0000000000000) == none           -- −1
#guard fptoi true 1 .half (H 0xBC00) == some 1                        -- −1 fits i1
#guard fptoi true 64 .half (H 0x7C00) == none && fptoi false 16 .bfloat (B 0x7FC1) == none
#guard fptoi true 128 .fp128 (Q 0x407E0000000000000000000000000000) == none  -- 2^127
-- sitofp / uitofp: rounded to nearest even, overflow to ∞, zero is +0.
#guard itofp true .double (BitVec.ofInt 32 (-3)) == D 0xC008000000000000
#guard itofp false .double (BitVec.ofNat 64 0x20000000000001) == D 0x4340000000000000  -- 2^53 + 1
#guard itofp false .double (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) == D 0x43F0000000000000
#guard itofp false .half (BitVec.ofNat 32 70000) == H 0x7C00
#guard itofp true .float (0 : BitVec 8) == S 0
#guard itofp true .bfloat (BitVec.ofInt 128 (-1)) == B 0xBF80

/-! ## Round to integral and square root -/

#guard roundInt .round .preferred .double (D 0x4004000000000000) == .bits (D 0x4008000000000000)
#guard roundInt .roundeven .preferred .double (D 0x4004000000000000) == .bits (D 0x4000000000000000)
#guard roundInt .floor .preferred .half (H 0xB800) == .bits (H 0xBC00)        -- −0.5 → −1
#guard roundInt .ceil .preferred .half (H 0xB800) == .bits (H 0x8000)         -- −0.5 → −0
#guard roundInt .trunc .preferred .float (S 0xBF7FFFFF) == .bits (S 0x80000000)
#guard roundInt .round .preferred .bfloat (B 0x3F00) == .bits (B 0x3F80)      -- 0.5 → 1
#guard roundInt .roundeven .preferred .bfloat (B 0x3F00) == .bits (B 0x0000)  -- 0.5 → 0
#guard (roundInt .floor .propagate .double (D 0x7FF0000000000001)).dflt == D 0x7FF8000000000001
#guard sqrt .preferred .double (D 0x4010000000000000) == .bits (D 0x4000000000000000)
#guard sqrt .preferred .half (H 0x8000) == .bits (H 0x8000)                   -- √−0 = −0
#guard (sqrt .preferred .float (S 0xBF800000)).isNaN                          -- √−1
#guard sqrt .preferred .fp128 (Q 0x7FFF0000000000000000000000000000) ==
  .bits (Q 0x7FFF0000000000000000000000000000)

/-! ## Classes -/

#guard [D 0x7FF0000000000001, D 0x7FF8000000000000, D 0xFFF0000000000000, D 0xBFF0000000000000,
  D 0x8000000000000001, D 0x8000000000000000, D 0, D 1, D 0x3FF0000000000000,
  D 0x7FF0000000000000].map (fun x => (classIdx .double x).val) == List.range 10
#guard [H 0x7C01, H 0x7E00, H 0xFC00, H 0xBC00, H 0x8001, H 0x8000, H 0, H 1, H 0x3C00,
  H 0x7C00].map (fun x => (classIdx .half x).val) == List.range 10
#guard isClass 3 .bfloat (B 0xFFC1) && !isClass 3 .bfloat (B 0xFF80)    -- `nan` = 3
#guard isClass 516 .fp128 (Q 0xFFFF0000000000000000000000000000)       -- `inf` = 516
#guard isClass 144 .float (S 0x00000001) && !isClass 144 .float (S 0x00800000)  -- `sub` = 144

end LLVM2Lean.Tests.IR.Value.Float.Edge
