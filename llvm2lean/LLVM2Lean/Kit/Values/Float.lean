import LLVM2Lean.IR.Value.Float.Basic
import LLVM2Lean.ProofKit.Values.Trunc

/-!
# Values: `fptosi`/`fptoui` against the float's rational value

What a prover gets: the result of a float-to-integer conversion (`FP.fptoi`, LLVM's `fptosi` and
`fptoui`) through the operand's value as a rational (`fpRat`, `FVM.IEEEFloat.toRat?`), with no
rounding code left in the goal:

* `fptoi_eq_toRat`: `FP.fptoi` is the truncation `truncQ` of the rational value when it fits the
  integer type, `none` (poison) otherwise and on a NaN or an infinity. `fptoi_double_eq` is the same
  at `double`, stated on `BitVec 64` so that it rewrites the operand the `fptosi` spec leaves.
* `fptoi_of_fits`, `fptoi_of_not_fits`, `fptoi_of_fpRat_none`: the three cases, with the range
  stated as `ProofKit.Values.FitsTrunc` (no division: `decide` settles it on a literal operand).
* `fptoi_double_of_fits`, `fptoi_float_of_fits` and the other two cases: the same on `BitVec 64`
  and `BitVec 32`, for `rw` on the terms a walk leaves.
* `fpRat_den_pos`: the denominator of the rational value is positive.

Both case studies of `float_to_int` prove these too (`LLVM2Lean/Tests/CaseStudies/Kit/FloatConv/Float.lean`,
`LLVM2Lean/Tests/CaseStudies/Second/FloatToInt.lean`); this is that proof, once.
-/

namespace LLVMKit.Values

open LLVM2Lean LLVM2Lean.IR Float.Model Float.Model.UnpackedFloat ProofKit.Values

/-- **The value of a float `x` of format `f` as a rational**: `some (negative, n, d)` for `±n/d`,
`none` for a NaN or an infinity (`FVM.IEEEFloat.toRat?` of the operand's IEEE encoding). -/
abbrev fpRat (f : FTy) (x : BitVec f.width) : Option (Bool × Nat × Nat) :=
  FVM.IEEEFloat.toRat? f.fmt (FP.core f x)

/-- Shifting an extended mantissa right by `k` divides its mantissa by `2^k`. -/
theorem shiftRight_mantissa (em : ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => show (Nat.repeat ExtendedMantissa.shiftRightOne 0 em).mantissa = _; simp [Nat.repeat]
  | succ k ih =>
    show (ExtendedMantissa.shiftRightOne (em >>> k)).mantissa = _
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- **Core's truncation of a finite float** `(-1)^s · m · 2^e` is `⌊m · 2^e⌋` with the sign: the
quotient of `m · 2^max(e,0)` by `2^max(-e,0)`. -/
theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt s m e = s.apply ((m * 2 ^ e.toNat / 2 ^ (-e).toNat : Nat) : Int) := by
  unfold UnpackedFloat.roundToInt decreaseExponent shiftToExponent
  dsimp only
  rw [shiftRight_mantissa]
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, Int.sub_zero, Nat.shiftLeft_eq]
  rw [show (0 - (e - ((e.toNat : Nat) : Int))).toNat = (-e).toNat by omega]

/-- **`fptosi`/`fptoui` through the rational value**: the operand's value (`fpRat`) truncated toward
zero when it fits the integer type; `none` (poison) for a NaN, an infinity, or a truncated value
out of range (`LangRef c46feed:13344-13346`, `:13381-13383`). -/
theorem fptoi_eq_toRat (signed : Bool) (w : Nat) (f : FTy) (x : BitVec f.width) :
    FP.fptoi signed w f x = match fpRat f x with
      | some q => if InIntRange signed w (truncQ q) then some (BitVec.ofInt w (truncQ q)) else none
      | none => none := by
  rw [FP.fptoi_core]
  unfold fpRat FVM.IEEEFloat.toRat? FP.unpack
  rcases FVM.IEEEFloat.unpack f.fmt (FP.core f x) with s | _ | s | ⟨s, m, e, h⟩
  · rfl
  · rfl
  · have h1 : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    have h2 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    cases s <;> cases signed <;> simp [truncQ, InIntRange] <;> omega
  · dsimp only
    rw [roundToInt_eq]
    cases s <;> cases signed <;> rfl

/-- `fptoi_eq_toRat` at `double`, stated on `BitVec 64` so that it rewrites the operand as the
`fptosi` spec leaves it (`rw` does not see `BitVec FTy.double.width` as `BitVec 64`). -/
theorem fptoi_double_eq (signed : Bool) (w : Nat) (x : BitVec 64) :
    FP.fptoi signed w .double x = match fpRat .double x with
      | some q => if InIntRange signed w (truncQ q) then some (BitVec.ofInt w (truncQ q)) else none
      | none => none :=
  fptoi_eq_toRat signed w .double x

/-- The denominator of a float's rational value is positive. -/
theorem fpRat_den_pos {f : FTy} {x : BitVec f.width} {ng : Bool} {n d : Nat}
    (h : fpRat f x = some (ng, n, d)) : 0 < d := by
  unfold fpRat FVM.IEEEFloat.toRat? at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · omega
  · rw [← h.2.2]; exact Nat.two_pow_pos _

/-- **In range, the truncated value**: when `x`'s value `±n/d` truncates into the integer type
(`FitsTrunc`, decided on literals), `fptosi`/`fptoui` give that truncation. -/
theorem fptoi_of_fits {signed : Bool} {w : Nat} {f : FTy} {x : BitVec f.width} {ng : Bool}
    {n d : Nat} (hq : fpRat f x = some (ng, n, d)) (hr : FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w f x = some (BitVec.ofInt w (truncQ (ng, n, d))) := by
  rw [fptoi_eq_toRat, hq]
  simp only [(truncQ_fits_iff signed w (fpRat_den_pos hq)).2 hr, ite_true]

/-- **Out of range, poison** (`none`): the truncation of `x`'s value does not fit. -/
theorem fptoi_of_not_fits {signed : Bool} {w : Nat} {f : FTy} {x : BitVec f.width} {ng : Bool}
    {n d : Nat} (hq : fpRat f x = some (ng, n, d)) (hr : ¬ FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w f x = none := by
  rw [fptoi_eq_toRat, hq]
  simp only [mt (truncQ_fits_iff signed w (fpRat_den_pos hq)).1 hr, ite_false]

/-- **A NaN or an infinity, poison** (`none`). -/
theorem fptoi_of_fpRat_none {signed : Bool} {w : Nat} {f : FTy} {x : BitVec f.width}
    (hq : fpRat f x = none) : FP.fptoi signed w f x = none := by
  rw [fptoi_eq_toRat, hq]

/-! ## At `double` and `float`, on literal widths -/

/-- `fptoi_of_fits` at `double`, on `BitVec 64` (`rw` sees the operand the `fptosi` spec leaves). -/
theorem fptoi_double_of_fits {signed : Bool} {w : Nat} {x : BitVec 64} {ng : Bool} {n d : Nat}
    (hq : fpRat .double x = some (ng, n, d)) (hr : FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w .double x = some (BitVec.ofInt w (truncQ (ng, n, d))) :=
  fptoi_of_fits hq hr

/-- `fptoi_of_not_fits` at `double`, on `BitVec 64`. -/
theorem fptoi_double_of_not_fits {signed : Bool} {w : Nat} {x : BitVec 64} {ng : Bool} {n d : Nat}
    (hq : fpRat .double x = some (ng, n, d)) (hr : ¬ FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w .double x = none :=
  fptoi_of_not_fits hq hr

/-- `fptoi_of_fpRat_none` at `double`, on `BitVec 64`. -/
theorem fptoi_double_of_fpRat_none {signed : Bool} {w : Nat} {x : BitVec 64}
    (hq : fpRat .double x = none) : FP.fptoi signed w .double x = none :=
  fptoi_of_fpRat_none hq

/-- `fptoi_of_fits` at `float`, on `BitVec 32` (`rw` sees the operand the `fptosi` spec leaves). -/
theorem fptoi_float_of_fits {signed : Bool} {w : Nat} {x : BitVec 32} {ng : Bool} {n d : Nat}
    (hq : fpRat .float x = some (ng, n, d)) (hr : FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w .float x = some (BitVec.ofInt w (truncQ (ng, n, d))) :=
  fptoi_of_fits hq hr

/-- `fptoi_of_not_fits` at `float`, on `BitVec 32`. -/
theorem fptoi_float_of_not_fits {signed : Bool} {w : Nat} {x : BitVec 32} {ng : Bool} {n d : Nat}
    (hq : fpRat .float x = some (ng, n, d)) (hr : ¬ FitsTrunc signed w (ng, n, d)) :
    FP.fptoi signed w .float x = none :=
  fptoi_of_not_fits hq hr

/-- `fptoi_of_fpRat_none` at `float`, on `BitVec 32`. -/
theorem fptoi_float_of_fpRat_none {signed : Bool} {w : Nat} {x : BitVec 32}
    (hq : fpRat .float x = none) : FP.fptoi signed w .float x = none :=
  fptoi_of_fpRat_none hq

end LLVMKit.Values
