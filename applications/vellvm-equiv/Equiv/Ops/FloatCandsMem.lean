import Equiv.Ops.Float
import Equiv.Differences.D0011Conv
import Equiv.Ops.FloatConv

/-!
# Public candidate-membership facts for floating-point steps

`Equiv/Ops/Float.lean` proves, as `private` helpers, that Vellvm's result bits are among
LLVM2Lean's candidates for `fadd`/`fsub`/`fmul`/`fdiv` and `fneg`. The operation step needs them
outside that file. This file restates them publicly under `Equiv.Ops.FloatCands`, with the same
proofs. The file adds:

* the combined forms `fbin64_mem` / `fbin32_mem`: Vellvm's `double_op` / `float_op` result
  (`AOp.v64` / `AOp.v32`, `DynamicValues.lean:944-958`) is one of `fbinCands` at the matching
  LLVM2Lean opcode, for every flag set without `nnan` / `ninf` (D-0034);
* `fneg64_mem` / `fneg32_mem`: Vellvm's `eval_fneg_base` result (`Float.neg` / `Float32.neg`,
  `DynamicValues.lean:999-1002`) is one of `fnegCands`;
* the conversions, as pure facts extracted from `Differences/D0011Conv.lean`'s `ext_e3` /
  `trunc_e3`:
  * `fpext_nan_mem`: on a NaN `float`, `float_to_double`'s bits (`Conversion.lean:57`) are among
    `fpcastCands … .float .double`;
  * `fptrunc_nan_mem`: on a NaN `double`, `double_to_float`'s bits (`:61`) are among
    `fpcastCands … .double .float`.

  Both hold for either `NanDefault` and any flags without `nnan` / `ninf`.

These are statements about candidate lists only (no oracle, no state). The rule-6 examples at the
end instantiate each lemma at a concrete value.
-/

namespace Equiv.Ops.FloatCands

open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops.FloatRound (AOp)
open Vellvm.Numeric
open LLVM2Lean.IR (FFlags FTy NanDefault FBinOp)

/-! ## The `Float.lean` helpers, public -/

/-- Without flags, `fbinCands` is the operation's candidates, once each. -/
theorem fbinCands_none (nd : NanDefault) (op : FBinOp) (f : FTy) (x y : BitVec f.width) :
    LLVM2Lean.IR.fbinCands nd op {} f x y = (op.bits nd f x y).cands.eraseDups := by
  simp [LLVM2Lean.IR.fbinCands, LLVM2Lean.IR.flagCands, LLVM2Lean.IR.nszOpd]

/-- Without `nnan`/`ninf`, every candidate of the operation on the operands themselves is one of
`fbinCands` (`nsz` only adds operand sign choices). -/
theorem fbinCands_mem (nd : NanDefault) (op : FBinOp) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (f : FTy) (x y : BitVec f.width)
    {c : BitVec f.width} (hc : c ∈ (op.bits nd f x y).cands) :
    c ∈ LLVM2Lean.IR.fbinCands nd op fl f x y := by
  simp only [LLVM2Lean.IR.fbinCands, LLVM2Lean.IR.flagCands, hnnan, hninf, Bool.false_and,
    Bool.or_false, Bool.false_eq_true, ite_false, List.mem_eraseDups, List.mem_flatMap,
    List.mem_map]
  refine ⟨_, ⟨x, ?_, y, ?_, rfl⟩, hc⟩ <;>
  · unfold LLVM2Lean.IR.nszOpd; split <;> simp

/-- Vellvm's `double` result is among LLVM2Lean's candidates of the same operation
(`FloatRound.bits64`; a NaN result through `nan64_mem`). -/
theorem v64_mem (op : AOp) (nd : NanDefault) (f g : Bits.binary64) :
    toBits64 (op.v64 f g) ∈
      (LLVM2Lean.IR.FBinOp.bits op.l nd .double (toBits64 f) (toBits64 g)).cands := by
  erw [Equiv.Ops.FloatRound.bits64 op nd f g]
  cases h : Binary.is_nan 53 1024 (op.v64 f g)
  · simp only [Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]
    exact List.mem_singleton_self _
  · simp only [ite_true]; rw [Equiv.Ops.FloatRound.nan64 op f g h]
    exact Equiv.Ops.FloatRound.nan64_mem nd f g

/-- The same at `float`. -/
theorem v32_mem (op : AOp) (nd : NanDefault) (f g : Bits.binary32) :
    toBits32 (op.v32 f g) ∈
      (LLVM2Lean.IR.FBinOp.bits op.l nd .float (toBits32 f) (toBits32 g)).cands := by
  erw [Equiv.Ops.FloatRound.bits32 op nd f g]
  cases h : Binary.is_nan 24 128 (op.v32 f g)
  · simp only [Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]
    exact List.mem_singleton_self _
  · simp only [ite_true]; rw [Equiv.Ops.FloatRound.nan32 op f g h]
    exact Equiv.Ops.FloatRound.nan32_mem nd f g

/-- Without `nnan`/`ninf`, `fneg x` is one of `fnegCands`. -/
theorem fnegCands_mem (fl : FFlags) (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (f : FTy)
    (x : BitVec f.width) : LLVM2Lean.IR.FP.fneg x ∈ LLVM2Lean.IR.fnegCands fl f x := by
  simp only [LLVM2Lean.IR.fnegCands, hnnan, hninf, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ite_false, List.mem_map]
  refine ⟨x, ?_, rfl⟩
  unfold LLVM2Lean.IR.nszOpd; split <;> simp

/-- Without flags, `fnegCands` is `fneg x` alone. -/
theorem fnegCands_none (f : FTy) (x : BitVec f.width) :
    LLVM2Lean.IR.fnegCands {} f x = [LLVM2Lean.IR.FP.fneg x] := by
  simp [LLVM2Lean.IR.fnegCands, LLVM2Lean.IR.nszOpd]

/-! ## Combined forms -/

/-- **`fadd`/`fsub`/`fmul`/`fdiv` at `double`:** Vellvm's result bits are one of LLVM2Lean's
`fbinCands` at the same opcode, for any `NanDefault` and any flags without `nnan`/`ninf`. -/
theorem fbin64_mem (op : AOp) (nd : NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (f g : Bits.binary64) :
    toBits64 (op.v64 f g) ∈
      LLVM2Lean.IR.fbinCands nd op.l fl .double (toBits64 f) (toBits64 g) :=
  fbinCands_mem nd op.l fl hnnan hninf .double _ _ (v64_mem op nd f g)

/-- The same at `float`. -/
theorem fbin32_mem (op : AOp) (nd : NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (f g : Bits.binary32) :
    toBits32 (op.v32 f g) ∈
      LLVM2Lean.IR.fbinCands nd op.l fl .float (toBits32 f) (toBits32 g) :=
  fbinCands_mem nd op.l fl hnnan hninf .float _ _ (v32_mem op nd f g)

/-- **`fneg` at `double`:** Vellvm's `Float.neg` (`eval_fneg_base`, `DynamicValues.lean:1002`) bits
are one of `fnegCands`, NaNs included (`toBits64_neg`). -/
theorem fneg64_mem (fl : FFlags) (hnnan : fl.nnan = false) (hninf : fl.ninf = false)
    (f : Bits.binary64) :
    toBits64 (Floats.Float.neg f) ∈ LLVM2Lean.IR.fnegCands fl .double (toBits64 f) := by
  rw [Equiv.Bridge.Float.toBits64_neg]
  exact fnegCands_mem fl hnnan hninf .double _

/-- The same at `float` (`Float32.neg`, `DynamicValues.lean:1001`). -/
theorem fneg32_mem (fl : FFlags) (hnnan : fl.nnan = false) (hninf : fl.ninf = false)
    (f : Bits.binary32) :
    toBits32 (Floats.Float32.neg f) ∈ LLVM2Lean.IR.fnegCands fl .float (toBits32 f) := by
  rw [Equiv.Bridge.Float.toBits32_neg]
  exact fnegCands_mem fl hnnan hninf .float _

/-! ## Conversions on a NaN (from `D0011Conv`) -/

section Conv
open Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float)

/-- `fpext` of a NaN `float`: Vellvm's `float_to_double` bits are one of LLVM2Lean's
`fpcastCands` at either `NanDefault` and any flags without `nnan`/`ninf` (`D0011Conv.ext_mem`, lifted by `FConv.nan_mem_any`). -/
theorem fpext_nan_mem (nd : NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (g : Bits.binary32) (hn : Binary.is_nan 24 128 g = true) :
    toBits64 (float_to_double g) ∈ LLVM2Lean.IR.fpcastCands nd fl .float .double (toBits32 g) := by
  have hx : LLVM2Lean.IR.FP.isNaN .float (toBits32 g) = true := by
    rw [Equiv.Bridge.Float.isNaN_toBits32]; exact hn
  obtain ⟨f, hv, -, hb⟩ := Equiv.Differences.D0011Conv.vExt_nan (toBits32 g) hx
  have hfg : f = float_to_double g := by
    simp only [Equiv.Differences.D0011Conv.vExt, Equiv.Bridge.Float.ofBits32_toBits32] at hv
    cases hv; rfl
  subst hfg
  rw [hb]
  exact Equiv.Ops.FConv.mem_fpcastCands_gen nd fl hnnan hninf .float .double _
    (Equiv.Ops.FConv.nan_mem_any nd .float .double _ hx (by decide)
      (Equiv.Differences.D0011Conv.ext_mem _ hx))

/-- `fptrunc` of a NaN `double`: Vellvm's `double_to_float` bits are one of LLVM2Lean's
`fpcastCands` at either `NanDefault` and any flags without `nnan`/`ninf` (`D0011Conv.trunc_mem`, lifted by `FConv.nan_mem_any`). -/
theorem fptrunc_nan_mem (nd : NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (g : Bits.binary64) (hn : Binary.is_nan 53 1024 g = true) :
    toBits32 (double_to_float g) ∈ LLVM2Lean.IR.fpcastCands nd fl .double .float (toBits64 g) := by
  have hx : LLVM2Lean.IR.FP.isNaN .double (toBits64 g) = true := by
    rw [Equiv.Bridge.Float.isNaN_toBits64]; exact hn
  obtain ⟨f, hv, -, hb⟩ := Equiv.Differences.D0011Conv.vTrunc_nan (toBits64 g) hx
  have hfg : f = double_to_float g := by
    simp only [Equiv.Differences.D0011Conv.vTrunc, Equiv.Bridge.Float.ofBits64_toBits64] at hv
    cases hv; rfl
  subst hfg
  rw [hb]
  exact Equiv.Ops.FConv.mem_fpcastCands_gen nd fl hnnan hninf .double .float _
    (Equiv.Ops.FConv.nan_mem_any nd .double .float _ hx (by decide)
      (Equiv.Differences.D0011Conv.trunc_mem _ hx))

end Conv

/-! ## Examples (rule 6: each lemma at a concrete value, and mutations) -/

section Examples
open Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float)

/-- `fadd double 1.5, 2.0 = 3.5`: Vellvm's bits are the single candidate. -/
example : toBits64 (AOp.v64 .add (ofBits64 0x3FF8000000000000#64) (ofBits64 0x4000000000000000#64))
    = 0x400C000000000000#64 := by decide
example : toBits64 (AOp.v64 .add (ofBits64 0x3FF8000000000000#64) (ofBits64 0x4000000000000000#64)) ∈
    LLVM2Lean.IR.fbinCands .preferred .fadd {} .double
      (toBits64 (ofBits64 0x3FF8000000000000#64)) (toBits64 (ofBits64 0x4000000000000000#64)) :=
  fbin64_mem .add .preferred {} rfl rfl _ _
/-- Mutation (value): `3.0` is not a candidate of `fadd 1.5, 2.0`. -/
example : (LLVM2Lean.IR.fbinCands .preferred .fadd {} .double 0x3FF8000000000000#64
    0x4000000000000000#64).contains 0x4008000000000000#64 = false := by decide
/-- `fadd double sNaN(1), 3.14` (`tests/llvm-arith/double/snan.ll`, D-0011): Vellvm keeps the
signalling NaN, which is one of the candidates at the `.propagate` default too. -/
example : toBits64 (AOp.v64 .add (ofBits64 0x7FF0000000000001#64) (ofBits64 0x40091EB851EB851F#64))
    = 0x7FF0000000000001#64 := by decide
example : toBits64 (AOp.v64 .add (ofBits64 0x7FF0000000000001#64) (ofBits64 0x40091EB851EB851F#64)) ∈
    LLVM2Lean.IR.fbinCands .propagate .fadd {} .double
      (toBits64 (ofBits64 0x7FF0000000000001#64)) (toBits64 (ofBits64 0x40091EB851EB851F#64)) :=
  fbin64_mem .add .propagate {} rfl rfl _ _
/-- `fdiv float 1.0, 1024.0` (`tests/llvm-arith/float/float_fdiv.ll`). The corpus program has no
flags (`float_fdiv.ll:12`); `nsz` is added here only to exercise the flag argument. -/
example : toBits32 (AOp.v32 .div (ofBits32 0x3F800000#32) (ofBits32 0x44800000#32)) ∈
    LLVM2Lean.IR.fbinCands .preferred .fdiv {nsz := true} .float
      (toBits32 (ofBits32 0x3F800000#32)) (toBits32 (ofBits32 0x44800000#32)) :=
  fbin32_mem .div .preferred {nsz := true} rfl rfl _ _
/-- Mutation (flag premise): under `nnan`, a NaN result has no candidate at all (poison), so
`hnnan` is needed. -/
example : LLVM2Lean.IR.fbinCands .preferred .fadd {nnan := true} .double
    0x7FF0000000000001#64 0x40091EB851EB851F#64 = [] := by decide
/-- Mutation (flag premise): under `ninf`, an infinite operand (`+inf + 1.0`) has no candidate
(poison), so `hninf` is needed. -/
example : LLVM2Lean.IR.fbinCands .preferred .fadd {ninf := true} .double
    0x7FF0000000000000#64 0x3FF0000000000000#64 = [] := by decide

/-- `fneg` of the signalling NaN `0x7FF0000000000001` and of the `float` `1.0`. -/
example : toBits64 (Floats.Float.neg (ofBits64 0x7FF0000000000001#64)) ∈
    LLVM2Lean.IR.fnegCands {} .double (toBits64 (ofBits64 0x7FF0000000000001#64)) :=
  fneg64_mem {} rfl rfl _
example : toBits32 (Floats.Float32.neg (ofBits32 0x3F800000#32)) ∈
    LLVM2Lean.IR.fnegCands {} .float (toBits32 (ofBits32 0x3F800000#32)) :=
  fneg32_mem {} rfl rfl _
example : LLVM2Lean.IR.fnegCands {} .double 0x7FF0000000000001#64 = [0xFFF0000000000001#64] :=
  (fnegCands_none .double _).trans (by rfl)
example : LLVM2Lean.IR.fbinCands .preferred .fadd {} .double 0x3FF8000000000000#64 0x4000000000000000#64
    = [0x400C000000000000#64] :=
  (fbinCands_none .preferred .fadd .double _ _).trans (by rfl)
/-- Mutation (payload): the quieted NaN is not among `fneg`'s candidates. -/
example : (LLVM2Lean.IR.fnegCands {} .double 0x7FF0000000000001#64).contains 0xFFF8000000000001#64
    = false := by decide

/-- `fpext float sNaN 0x7FA00000`: Vellvm's `0x7FF4000000000000` is a candidate at both defaults. -/
example : toBits64 (float_to_double (ofBits32 0x7FA00000#32)) ∈
    LLVM2Lean.IR.fpcastCands .propagate {} .float .double (toBits32 (ofBits32 0x7FA00000#32)) :=
  fpext_nan_mem .propagate {} rfl rfl _ (by decide)
example : toBits64 (float_to_double (ofBits32 0x7FA00000#32)) ∈
    LLVM2Lean.IR.fpcastCands .preferred {nsz := true} .float .double (toBits32 (ofBits32 0x7FA00000#32)) :=
  fpext_nan_mem .preferred {nsz := true} rfl rfl _ (by decide)
/-- `fptrunc double 0xFFF0000000000001`: Vellvm's quieted `float` NaN is a candidate. -/
example : toBits32 (double_to_float (ofBits64 0xFFF0000000000001#64)) ∈
    LLVM2Lean.IR.fpcastCands .propagate {} .double .float (toBits64 (ofBits64 0xFFF0000000000001#64)) :=
  fptrunc_nan_mem .propagate {} rfl rfl _ (by decide)
/-- Mutation (flag premise): under `nnan`, `fpext` of a NaN has no candidate (poison). -/
example : LLVM2Lean.IR.fpcastCands .preferred {nnan := true} .float .double 0x7FA00000#32 = [] := by
  decide
/-- Mutation (NaN premise): for the non-NaN `1.0`, `fpext`'s only candidate is `1.0` itself, so a
NaN pattern is not a candidate. -/
example : (LLVM2Lean.IR.fpcastCands .propagate {} .float .double 0x3F800000#32).contains
    0x7FF4000000000000#64 = false := by decide

end Examples

end Equiv.Ops.FloatCands
