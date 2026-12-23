import FVM.Libraries.IEEEFloat

/-!
# The library under RISC-V's floating-point interface

sail-riscv's model calls its floating-point operations through one interface
(`model/core/softfloat_interface.sail`): each takes the 3-bit rounding mode and returns the five
accrued flags with the result, `NV DZ OF UF NX` from the top bit down. Its C emulator implements
them with Berkeley SoftFloat, release 3e, built for RISC-V. This module defines functions of each
family over the library, as a language for RISC-V does, and checks them on cases whose results
follow from IEEE 754-2019 and from SoftFloat's RISC-V specialization
(`source/RISCV/specialize.h`): the canonical NaN as every NaN result (`defaultNaNF32UI`, `:142`),
and saturated conversions to integers (`i32_fromNaN` … `ui32_fromNegOverflow`, `:54-59`), at
SoftFloat commit `0a5ad290`. The other choice of each flag option (`Config`), which RISC-V does not
make, is checked beside RISC-V's, on cases whose results follow from IEEE 754-2019.
-/

open FVM.IEEEFloat

namespace FVM.Tests.IEEEFloat.Riscv

/-- The rounding mode of a static encoding (0 to 4); 5 and 6 are reserved and 7 selects the
dynamic mode, which the model resolves before calling. -/
def rmOf (rm : BitVec 3) : RoundingMode :=
  match rm.toNat with
  | 1 => .rtz | 2 => .rdn | 3 => .rup | 4 => .rna | _ => .rne

/-- The accrued-exception bits `NV DZ OF UF NX`. -/
def fflags (f : Flags) : BitVec 5 :=
  BitVec.ofBool f.invalid ++ BitVec.ofBool f.divByZero ++ BitVec.ofBool f.overflow ++
    BitVec.ofBool f.underflow ++ BitVec.ofBool f.inexact

def cfg : Config := {}

def res (o : Out binary32) : BitVec 5 × BitVec 32 :=
  let (r, f) := o.toBits (canonicalNaN binary32)
  (fflags f, r)

def f32Add (rm : BitVec 3) (x y : BitVec 32) := res (add cfg binary32 (rmOf rm) x y)
def f32Mul (rm : BitVec 3) (x y : BitVec 32) := res (mul cfg binary32 (rmOf rm) x y)
def f32Div (rm : BitVec 3) (x y : BitVec 32) := res (div cfg binary32 (rmOf rm) x y)
def f32MulAdd (rm : BitVec 3) (x y z : BitVec 32) := res (fma cfg binary32 (rmOf rm) x y z)
def f32Sqrt (rm : BitVec 3) (x : BitVec 32) := res (sqrt cfg binary32 (rmOf rm) x)
def f64ToF32 (rm : BitVec 3) (x : BitVec 64) := res (convert cfg binary64 binary32 (rmOf rm) x)
def i32ToF32 (rm : BitVec 3) (x : BitVec 32) := res (ofInt cfg binary32 (rmOf rm) x.toInt)
def f32RoundToInt (rm : BitVec 3) (x : BitVec 32) (exact : Bool) :=
  res (roundToIntegral binary32 (rmOf rm) exact x)

/-- `fcvt.w.s`: saturated, a NaN to the largest integer. -/
def f32ToI32 (rm : BitVec 3) (x : BitVec 32) : BitVec 5 × BitVec 32 :=
  let (r, f) := toInt binary32 (rmOf rm) true 32 true x
  (fflags f, match r with
    | .ok v => v | .nan | .over false => 0x7FFFFFFF#32 | .over true => 0x80000000#32)

/-- `fcvt.wu.s`: saturated, a NaN to the largest integer. -/
def f32ToUi32 (rm : BitVec 3) (x : BitVec 32) : BitVec 5 × BitVec 32 :=
  let (r, f) := toInt binary32 (rmOf rm) false 32 true x
  (fflags f, match r with
    | .ok v => v | .nan | .over false => 0xFFFFFFFF#32 | .over true => 0#32)

def f32Lt (x y : BitVec 32) := let (b, f) := lt binary32 true x y; (fflags f, b)
def f32Lt_quiet (x y : BitVec 32) := let (b, f) := lt binary32 false x y; (fflags f, b)
def f32Eq (x y : BitVec 32) := let (b, f) := eq binary32 false x y; (fflags f, b)

/-! ## Rounding modes: `1 + 2^-24`, a tie, and its negation -/

#guard f32Add 0 0x3F800000#32 0x33800000#32 == (0b00001#5, 0x3F800000#32)
#guard f32Add 1 0x3F800000#32 0x33800000#32 == (0b00001#5, 0x3F800000#32)
#guard f32Add 2 0x3F800000#32 0x33800000#32 == (0b00001#5, 0x3F800000#32)
#guard f32Add 3 0x3F800000#32 0x33800000#32 == (0b00001#5, 0x3F800001#32)
#guard f32Add 4 0x3F800000#32 0x33800000#32 == (0b00001#5, 0x3F800001#32)
#guard f32Add 2 0xBF800000#32 0xB3800000#32 == (0b00001#5, 0xBF800001#32)
#guard f32Add 3 0xBF800000#32 0xB3800000#32 == (0b00001#5, 0xBF800000#32)

/-! ## Exact zero sums: `−0` under roundTowardNegative only (§6.3) -/

#guard f32Add 0 0x3F800000#32 0xBF800000#32 == (0#5, 0x00000000#32)
#guard f32Add 2 0x3F800000#32 0xBF800000#32 == (0#5, 0x80000000#32)
#guard f32Add 2 0x00000000#32 0x80000000#32 == (0#5, 0x80000000#32)

/-! ## Overflow: an infinity or the largest finite value, by mode and sign (§7.4) -/

#guard f32Mul 0 0x7F7FFFFF#32 0x40000000#32 == (0b00101#5, 0x7F800000#32)
#guard f32Mul 1 0x7F7FFFFF#32 0x40000000#32 == (0b00101#5, 0x7F7FFFFF#32)
#guard f32Mul 2 0x7F7FFFFF#32 0x40000000#32 == (0b00101#5, 0x7F7FFFFF#32)
#guard f32Mul 2 0xFF7FFFFF#32 0x40000000#32 == (0b00101#5, 0xFF800000#32)
#guard f32Mul 3 0xFF7FFFFF#32 0x40000000#32 == (0b00101#5, 0xFF7FFFFF#32)

/-! ## Underflow: tiny after rounding and inexact (§7.5)

`(2 − 2^-23) · 2^-127 = 2^-126 − 2^-150` has 24 significant bits: rounded with an unbounded
exponent range it stays below `2^-126`, so it is tiny, though rounding to the format gives the
smallest normal number. SoftFloat's RISC-V build detects tininess after rounding
(`source/RISCV/specialize.h:48`; `source/s_roundPackToF32.c:68-80`). -/

#guard f32Mul 0 0x3FFFFFFF#32 0x00400000#32 == (0b00011#5, 0x00800000#32)
#guard f32Mul 1 0x3FFFFFFF#32 0x00400000#32 == (0b00011#5, 0x007FFFFF#32)
-- `2^-126 − 2^-151`: rounds to `2^-126` at full precision, so not tiny.
#guard f64ToF32 0 0x380FFFFFF0000000#64 == (0b00001#5, 0x00800000#32)
-- an exact subnormal result raises nothing
#guard f32Mul 0 0x00000002#32 0x3F000000#32 == (0#5, 0x00000001#32)

/-! ## Underflow with tininess detected before rounding (§7.5(b))

`2^-126 (1 − 2^-26)` and `2^-126 (1 + 2^-26)`, converted from binary64, both give the smallest
normal number `2^-126` at roundTiesToEven, inexact. The first lies below `2^-126`, so it is tiny
before rounding; rounded with an unbounded exponent range it is `2^-126`, so it is not tiny after.
It alone raises underflow, and only under tininess before rounding. The product
`(1 + 2^-23) (2^-126 − 2^-149) = 2^-126 (1 − 2^-46)` behaves as the first value. Toward zero the
first value gives the largest subnormal number, tiny either way. -/

def before : Config := { tininess := .beforeRounding }

def f64ToF32Before (rm : BitVec 3) (x : BitVec 64) :=
  res (convert before binary64 binary32 (rmOf rm) x)
def f32MulBefore (rm : BitVec 3) (x y : BitVec 32) := res (mul before binary32 (rmOf rm) x y)

#guard f64ToF32 0 0x380FFFFFF8000000#64 == (0b00001#5, 0x00800000#32)
#guard f64ToF32Before 0 0x380FFFFFF8000000#64 == (0b00011#5, 0x00800000#32)
#guard f64ToF32 0 0x3810000004000000#64 == (0b00001#5, 0x00800000#32)
#guard f64ToF32Before 0 0x3810000004000000#64 == (0b00001#5, 0x00800000#32)
#guard f32Mul 0 0x3F800001#32 0x007FFFFF#32 == (0b00001#5, 0x00800000#32)
#guard f32MulBefore 0 0x3F800001#32 0x007FFFFF#32 == (0b00011#5, 0x00800000#32)
#guard f64ToF32 1 0x380FFFFFF8000000#64 == (0b00011#5, 0x007FFFFF#32)
#guard f64ToF32Before 1 0x380FFFFFF8000000#64 == (0b00011#5, 0x007FFFFF#32)

/-! ## Invalid and division by zero; every NaN result is the canonical NaN -/

#guard f32Div 0 0x3F800000#32 0x00000000#32 == (0b01000#5, 0x7F800000#32)
#guard f32Div 0 0x00000000#32 0x00000000#32 == (0b10000#5, 0x7FC00000#32)
#guard f32Sqrt 0 0xBF800000#32 == (0b10000#5, 0x7FC00000#32)
#guard f32Sqrt 0 0x80000000#32 == (0#5, 0x80000000#32)
#guard f32Add 0 0x7F800001#32 0x3F800000#32 == (0b10000#5, 0x7FC00000#32)
#guard f32Add 0 0xFFC12345#32 0x3F800000#32 == (0#5, 0x7FC00000#32)
-- `0 × ∞ + qNaN` signals invalid (`source/s_mulAddF32.c:197-207`); the configuration can say no
#guard f32MulAdd 0 0x00000000#32 0x7F800000#32 0x7FC00000#32 == (0b10000#5, 0x7FC00000#32)
#guard (fma { fmaZeroInfQNaNInvalid := false } binary32 .rne 0x00000000#32 0x7F800000#32
  0x7FC00000#32).flags.invalid == false

/-! ## Conversions -/

#guard i32ToF32 0 0x01000001#32 == (0b00001#5, 0x4B800000#32)
#guard i32ToF32 3 0x01000001#32 == (0b00001#5, 0x4B800001#32)
#guard f64ToF32 0 0x7FF0000000000001#64 == (0b10000#5, 0x7FC00000#32)
#guard f32ToI32 0 0x7FC00000#32 == (0b10000#5, 0x7FFFFFFF#32)
#guard f32ToI32 0 0xFF800000#32 == (0b10000#5, 0x80000000#32)
#guard f32ToI32 0 0x4F000000#32 == (0b10000#5, 0x7FFFFFFF#32)
#guard f32ToI32 0 0xBFC00000#32 == (0b00001#5, 0xFFFFFFFE#32)
#guard f32ToI32 1 0xBFC00000#32 == (0b00001#5, 0xFFFFFFFF#32)
#guard f32ToUi32 1 0xBF800000#32 == (0b10000#5, 0#32)
#guard f32ToUi32 1 0xBF000000#32 == (0b00001#5, 0#32)
#guard f32RoundToInt 0 0x3FC00000#32 true == (0b00001#5, 0x40000000#32)
#guard f32RoundToInt 0 0x3FC00000#32 false == (0#5, 0x40000000#32)
#guard f32RoundToInt 2 0xBF000000#32 false == (0#5, 0xBF800000#32)
#guard f32RoundToInt 1 0xBF000000#32 false == (0#5, 0x80000000#32)

/-! ## Comparisons: a quiet NaN signals in a signalling comparison only (§5.11) -/

#guard f32Lt 0x7FC00000#32 0x3F800000#32 == (0b10000#5, false)
#guard f32Lt_quiet 0x7FC00000#32 0x3F800000#32 == (0#5, false)
#guard f32Eq 0x7FC00000#32 0x7FC00000#32 == (0#5, false)
#guard f32Eq 0x7F800001#32 0x3F800000#32 == (0b10000#5, false)
#guard f32Eq 0x80000000#32 0x00000000#32 == (0#5, true)
#guard f32Lt 0xBF800000#32 0x80000000#32 == (0#5, true)

/-- **The named default flag options are what the field defaults give.** -/
example : cfg = Config.riscv := rfl

/-- **The named default flag options are RISC-V's**: tininess after rounding, and invalid for
`fma(0, ∞, c)` with `c` a quiet NaN, each field's own named default. -/
example : Config.riscv = { tininess := .afterRounding, fmaZeroInfQNaNInvalid := true } := rfl
example : Config.riscv.tininess = Config.defaultTininess ∧
    Config.riscv.fmaZeroInfQNaNInvalid = Config.defaultFmaZeroInfQNaNInvalid := ⟨rfl, rfl⟩

/-- **At the default, tininess is detected after rounding.** -/
example : ∀ fmt rm s m e,
    Config.riscv.tiny fmt rm s m e .exact = tinyAfterRounding fmt rm s m e .exact := by
  intros; rw [Config.tiny_default (cfg := Config.riscv) rfl]

end FVM.Tests.IEEEFloat.Riscv
