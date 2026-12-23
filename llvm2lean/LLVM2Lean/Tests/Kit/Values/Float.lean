import LLVM2Lean.Kit.Values.Float

/-!
# Tests of `LLVM2Lean.Kit.Values.Float`

`fptosi`/`fptoui` on literal doubles and floats through the rational value, without unfolding the
conversion: the range is decided on the rational (`FitsTrunc`).
-/

namespace LLVMKitTests.Values.Float

open LLVM2Lean LLVM2Lean.IR LLVMKit.Values ProofKit.Values

/-- `fptosi double -123.9 to i32` is `-123`. -/
example : FP.fptoi true 32 .double 0xC05EF9999999999A#64 = some (-123#32) := by
  rw [fptoi_double_of_fits rfl (by decide)]; decide

/-- `fptosi double 2147483648.0 to i32` is poison (`none`). -/
example : FP.fptoi true 32 .double 0x41E0000000000000#64 = none :=
  fptoi_of_not_fits rfl (by decide)

/-- `fptoui double -0.75 to i32` is `0`. -/
example : FP.fptoi false 32 .double 0xBFE8000000000000#64 = some 0#32 := by
  rw [fptoi_double_of_fits rfl (by decide)]; decide

/-- A NaN converts to poison. -/
example : FP.fptoi true 32 .double 0x7FF8000000000000#64 = none := fptoi_of_fpRat_none rfl

/-- `fptosi float -128.9 to i8` is `-128`. -/
example : FP.fptoi true 8 .float 0xC300E666#32 = some (-128#8) := by
  rw [fptoi_float_of_fits rfl (by decide)]; decide

/-- The general form, at `double`, on the operand the `fptosi` spec leaves. -/
example (x : BitVec 64) (ng : Bool) (n d : Nat) (hq : fpRat .double x = some (ng, n, d))
    (hr : FitsTrunc true 32 (ng, n, d)) :
    FP.fptoi true 32 .double x = some (BitVec.ofInt 32 (truncQ (ng, n, d))) :=
  fptoi_of_fits hq hr

end LLVMKitTests.Values.Float
