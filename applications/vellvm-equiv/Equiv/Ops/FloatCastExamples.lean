import Equiv.Ops.FloatCast
import Equiv.Differences.D0011Conv

/-!
# Corpus instances of `fpext_nan`, `fptrunc_nan` and `bitcast_*`

`Equiv/Ops/FloatCast.lean` proves its statements and checks them on a few bit
patterns. This file instantiates them on a real program, Vellvm's own test
`third_party/vellvm/tests/llvm-arith/double/fpext_fptrunc_nan.ll`, whose four NaN functions are
each `bitcast` → `fpext`/`fptrunc` → `bitcast`:

| function | input bits | `ASSERT EQ` (Vellvm's expected result) |
|---|---|---|
| `@fpext_payload` (`:16-21`) | `i32 0x7FC00001` | `i64 0x7FF8000020000000` |
| `@fptrunc_payload` (`:24-29`) | `i64 0x7FF8000020000000` | `i32 0x7FC00001` |
| `@fptrunc_discards_low_bits` (`:32-37`) | `i64 0x7FF8000020000001` | `i32 0x7FC00001` |
| `@fptrunc_payload_vanishes` (`:41-46`) | `i64 0x7FF8000000000123` | `i32 0x7FC00000` |

For each function:
* **Vellvm** (`v_*`): the function body, the three conversions chained in `EOU` (`bitcastE`, the
  `bitcast` branch of `convert` by `convert_bitcast`, and `convert_pure`), returns the asserted
  value. The recorded `vellvm -i` run of this file (`data/vellvm-ocaml/.../
  fpext_fptrunc_nan.ll.vellvm-i.json`) has no result: the file has no `@main`, so the asserts are
  the reference.
* **LLVM2Lean**, one instruction at a time, as `FloatCast.lean` states them:
  - the two `bitcast`s return the same bits at every oracle: `@fpext_payload`'s `i32 → float`
    (`l_fpext_payload_bc1`) and `double → i64` (`l_fpext_payload_bc2`), and the `@fptrunc_*`
    functions' `i64 → double` (`l_fptrunc_bc1`, on `@fptrunc_payload`'s input) and
    `float → i32` (`l_fptrunc_bc2`, on `0x7FC00001`);
  - the NaN conversion (`fpext_nan`/`fptrunc_nan`, at any `FpCfg` and any flags without `nnan`):
    at every oracle the result is one of the listed candidates (`l_*_cands`), and some oracle gives
    Vellvm's value (`l_*_reach`).
* **Mutations**: Vellvm's result is not the plausible wrong answer (the quieted or unshifted
  payload, an infinity, a rounded payload), and no oracle gives LLVM2Lean a value outside the
  candidates (`l_*_not`). The D-0011 gap: at `Orc.zero` with `.preferred`, LLVM2Lean gives the
  preferred NaN, which is Vellvm's value only for `@fptrunc_payload_vanishes`
  (`D0011Conv.ext_det_iff`, `trunc_det_iff`; `l_*_zero`).

Examples only: no new definitions of semantics, no new relation. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/

open Equiv.Bridge (PtrMap ValRel)
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Vellvm.Numeric
open Equiv.Ops (runMG ResultRel)
open Equiv.Ops.FOps (dtD dtF)
open Equiv.Ops.FCast
open Vellvm.Semantics.Operations.Conversion (convert_pure float_to_double double_to_float)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (StG LHeap Who FpCfg FFlags fcastVal castVal CastFlags)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
set_option autoImplicit false

namespace Equiv.Ops.FCastEx

/-! ## Vellvm: the four function bodies -/

/-- `@fpext_payload`'s body on Vellvm's side. -/
def vExtBody (x : Integers.bit_int 32) : EOU Vellvm.Semantics.DynamicValues.dvalue :=
  bitcastE (dtI 32) (.DVALUE_Base (.DVALUE_I 32 x)) dtF >>= fun f =>
    convert_pure (.Fpext []) dtF f dtD >>= fun d => bitcastE dtD d (dtI 64)

/-- The `@fptrunc_*` bodies on Vellvm's side. -/
def vTruncBody (x : Integers.bit_int 64) : EOU Vellvm.Semantics.DynamicValues.dvalue :=
  bitcastE (dtI 64) (.DVALUE_Base (.DVALUE_I 64 x)) dtD >>= fun d =>
    convert_pure (.Fptrunc []) dtD d dtF >>= fun f => bitcastE dtF f (dtI 32)

/-- `r` returns the `iN` value whose bits are `b`. -/
def RetBits (n : positive) (r : EOU Vellvm.Semantics.DynamicValues.dvalue) (b : BitVec n.toNat) : Prop :=
  ∃ i, r = .raise_ret (.DVALUE_Base (.DVALUE_I n i)) ∧ Equiv.Bridge.Int.toBV n i = b

theorem vExtBody_eq (x : Integers.bit_int 32) :
    vExtBody x = .raise_ret (.DVALUE_Base (.DVALUE_I 64
      (Proofs.fb (float_to_double (Floats.Float32.of_bits x))))) := by
  unfold vExtBody; rw [Proofs.i2f32]; exact Proofs.f2i64 _

theorem vTruncBody_eq (x : Integers.bit_int 64) :
    vTruncBody x = .raise_ret (.DVALUE_Base (.DVALUE_I 32
      (Proofs.fb32 (double_to_float (Floats.Float.of_bits x))))) := by
  unfold vTruncBody; rw [Proofs.i2f64]; exact Proofs.f2i32 _

/-- Vellvm's `fpext` result bits on a `float` NaN: `convNaN` (`fpext_nan`, second conjunct). -/
theorem vExt_bits (i : Integers.bit_int 32) (x : BitVec 32) (hi : Floats.Float32.of_bits i = ofBits32 x)
    (hn : LLVM2Lean.IR.FP.isNaN .float x = true) :
    RetBits 64 (vExtBody i) (LLVM2Lean.IR.FP.convNaN .float .double x) := by
  refine ⟨_, vExtBody_eq _, ?_⟩
  rw [Proofs.fb_toBV]
  obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vExt_nan x hn
  have : g = float_to_double (Floats.Float32.of_bits i) := by
    rw [hi]; cases hg; rfl
  subst this; exact hb

/-- Vellvm's `fptrunc` result bits on a `double` NaN: `convNaN ||| quietMask`. -/
theorem vTrunc_bits (i : Integers.bit_int 64) (x : BitVec 64) (hi : Floats.Float.of_bits i = ofBits64 x)
    (hn : LLVM2Lean.IR.FP.isNaN .double x = true) :
    RetBits 32 (vTruncBody i)
      (LLVM2Lean.IR.FP.convNaN .double .float x ||| LLVM2Lean.IR.FP.quietMask .float) := by
  refine ⟨_, vTruncBody_eq _, ?_⟩
  rw [Proofs.fb32_toBV]
  obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vTrunc_nan x hn
  have : g = double_to_float (Floats.Float.of_bits i) := by
    rw [hi]; cases hg; rfl
  subst this; exact hb

/-- A Vellvm `double` whose bits are `x` is `ofBits64 x`. -/
theorem ofBits64_of {f : Floats.float} {x : BitVec 64} (h : toBits64 f = x) : f = ofBits64 x := by
  rw [← h, Equiv.Bridge.Float.ofBits64_toBits64]

theorem cExt : LLVM2Lean.IR.FP.convNaN .float .double 0x7FC00001#32 = 0x7FF8000020000000#64 := by
  apply BitVec.eq_of_toNat_eq; rw [Equiv.Differences.D0011Conv.convNaN_ext_toNat]; decide

theorem cTrunc (x : BitVec 64) (y : BitVec 32)
    (h : ((if x.msb then 2^31 else 0) + 255*2^23 + (x.toNat % 2^52) / 2^29) ||| 2^22 = y.toNat) :
    LLVM2Lean.IR.FP.convNaN .double .float x ||| LLVM2Lean.IR.FP.quietMask .float = y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, Equiv.Differences.D0011Conv.convNaN_trunc_toNat]
  exact (congrArg (· ||| (LLVM2Lean.IR.FP.quietMask .float).toNat) rfl).trans
    ((show (LLVM2Lean.IR.FP.quietMask .float).toNat = 2^22 by decide) ▸ h)

/-- `@fpext_payload` returns `i64 9221120237577961472` (`0x7FF8000020000000`), as asserted. -/
theorem v_fpext_payload :
    RetBits 64 (vExtBody (Integers.repr 32 2143289345)) 0x7FF8000020000000#64 :=
  cExt ▸ vExt_bits _ 0x7FC00001#32 rfl (by decide +kernel)

/-- `@fptrunc_payload` returns `i32 2143289345` (`0x7FC00001`), as asserted. -/
theorem v_fptrunc_payload :
    RetBits 32 (vTruncBody (Integers.repr 64 9221120237577961472)) 0x7FC00001#32 :=
  by
    have h := vTrunc_bits (Integers.repr 64 9221120237577961472) 0x7FF8000020000000#64
      (ofBits64_of (by decide)) (by decide +kernel)
    rwa [cTrunc 0x7FF8000020000000#64 0x7FC00001#32 (by decide +kernel)] at h

/-- `@fptrunc_discards_low_bits` returns `i32 2143289345` (`0x7FC00001`), as asserted. -/
theorem v_fptrunc_discards_low_bits :
    RetBits 32 (vTruncBody (Integers.repr 64 9221120237577961473)) 0x7FC00001#32 :=
  by
    have h := vTrunc_bits (Integers.repr 64 9221120237577961473) 0x7FF8000020000001#64
      (ofBits64_of (by decide)) (by decide +kernel)
    rwa [cTrunc 0x7FF8000020000001#64 0x7FC00001#32 (by decide +kernel)] at h

/-- `@fptrunc_payload_vanishes` returns `i32 2143289344` (`0x7FC00000`), as asserted. -/
theorem v_fptrunc_payload_vanishes :
    RetBits 32 (vTruncBody (Integers.repr 64 9221120237041090851)) 0x7FC00000#32 :=
  by
    have h := vTrunc_bits (Integers.repr 64 9221120237041090851) 0x7FF8000000000123#64
      (ofBits64_of (by decide)) (by decide +kernel)
    rwa [cTrunc 0x7FF8000000000123#64 0x7FC00000#32 (by decide +kernel)] at h

/-! ### Mutations on Vellvm's side -/

/-- `fpext` moves the payload up by 29 bits: not the unshifted `0x7FF8000000000001`. -/
example : ¬ RetBits 64 (vExtBody (Integers.repr 32 2143289345)) 0x7FF8000000000001#64 := by
  rintro ⟨i, hi, hb⟩
  obtain ⟨j, hj, hb'⟩ := v_fpext_payload
  rw [hi] at hj; cases hj; rw [hb] at hb'; exact absurd (congrArg BitVec.toNat hb') (by decide)

/-- The low payload bit of `@fptrunc_discards_low_bits` is dropped, not rounded up to `0x7FC00002`. -/
example : ¬ RetBits 32 (vTruncBody (Integers.repr 64 9221120237577961473)) 0x7FC00002#32 := by
  rintro ⟨i, hi, hb⟩
  obtain ⟨j, hj, hb'⟩ := v_fptrunc_discards_low_bits
  rw [hi] at hj; cases hj; rw [hb] at hb'; exact absurd (congrArg BitVec.toNat hb') (by decide)

/-- A payload that vanishes gives the quiet NaN, not the infinity `0x7F800000`. -/
example : ¬ RetBits 32 (vTruncBody (Integers.repr 64 9221120237041090851)) 0x7F800000#32 := by
  rintro ⟨i, hi, hb⟩
  obtain ⟨j, hj, hb'⟩ := v_fptrunc_payload_vanishes
  rw [hi] at hj; cases hj; rw [hb] at hb'; exact absurd (congrArg BitVec.toNat hb') (by decide)

/-! ## LLVM2Lean, one instruction at a time -/

section L
variable {H : Type} [LHeap H]

/-- The `fpext float 0x7FC00001 to double` NaN candidates, at either `NanDefault`. -/
def extCands : List (BitVec LLVM2Lean.IR.FTy.double.width) :=
  [0x7FF8000000000000#64, 0xFFF8000000000000#64, 0x7FF8000020000000#64, 0xFFF8000020000000#64]

/-- The `fptrunc` NaN candidates of `0x7FF8000020000000` and `0x7FF8000020000001`. -/
def truncCands : List (BitVec LLVM2Lean.IR.FTy.float.width) := [0x7FC00000#32, 0xFFC00000#32, 0x7FC00001#32, 0xFFC00001#32]

/-- The `fptrunc` NaN candidates of `0x7FF8000000000123`. -/
def truncCands0 : List (BitVec LLVM2Lean.IR.FTy.float.width) := [0x7FC00000#32, 0xFFC00000#32]

/-- A `List.all` membership check, as a subset statement. -/
theorem all_mem {w : Nat} {l m : List (BitVec w)} (h : l.all (m.elem ·) = true) : ∀ c ∈ l, c ∈ m :=
  fun c hc => List.elem_iff.mp (List.all_eq_true.mp h c hc)

theorem castNaN_ext (nd : LLVM2Lean.IR.NanDefault) :
    ∀ c ∈ (castNaN nd .float .double 0x7FC00001#32).cands, c ∈ extCands :=
  all_mem (by cases nd <;> decide)

theorem castNaN_ext_v (nd : LLVM2Lean.IR.NanDefault) :
    0x7FF8000020000000#64 ∈ (castNaN nd .float .double 0x7FC00001#32).cands :=
  List.mem_of_elem_eq_true (by cases nd <;> decide)

/-- `@fpext_payload`'s first `bitcast`, `i32 0x7FC00001 → float`, at every oracle (`bitcast_i2f32`). -/
theorem l_fpext_payload_bc1 [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtF
      (bitcastE (dtI 32) (.DVALUE_Base (.DVALUE_I 32 (Integers.repr 32 2143289345))) dtF)
      (runMG o (castVal .bitcast fl (.int 32) (.fp .float)
        (.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 2143289345))))) s) :=
  bitcast_i2f32 _ fl _ _ (.int 32 _) o s

/-- `@fpext_payload`'s `fpext`: at every oracle, one of `extCands` (`fpext_nan`). -/
theorem l_fpext_payload_cands (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (o : FVM.Orc)
    (s : StG H) : ∃ c ∈ extCands,
      runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) (.int 32 (.val 0x7FC00001#32))) s
        = .ok (.int 64 (.val c)) := by
  obtain ⟨c, hc, hr⟩ := (fpext_nan fp [] fl hnnan (ofBits32 0x7FC00001#32) (by decide) s).2.2.1 o
  rw [Equiv.Bridge.Float.toBits32_ofBits32] at hc hr
  exact ⟨c, castNaN_ext _ c hc, hr⟩

/-- `@fpext_payload`'s `fpext`: some oracle gives Vellvm's `0x7FF8000020000000` (E3). -/
theorem l_fpext_payload_reach (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (s : StG H) :
    ∃ o, runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) (.int 32 (.val 0x7FC00001#32))) s
      = .ok (.int 64 (.val 0x7FF8000020000000#64)) := by
  have h := (fpext_nan fp [] fl hnnan (ofBits32 0x7FC00001#32) (by decide) s).2.2.2.1
  rw [Equiv.Bridge.Float.toBits32_ofBits32] at h
  exact (h _ (castNaN_ext_v _)).2

/-- Mutation: no oracle gives the unshifted payload `0x7FF8000000000001`. -/
theorem l_fpext_payload_not (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (o : FVM.Orc)
    (s : StG H) :
    runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) (.int 32 (.val 0x7FC00001#32))) s
      ≠ .ok (.int 64 (.val 0x7FF8000000000001#64)) := by
  obtain ⟨c, hc, hr⟩ := l_fpext_payload_cands fp fl hnnan o s
  rw [hr]; intro h; cases h; exact absurd (List.elem_iff.mpr hc) (by decide)

/-- D-0011 at `Orc.zero`, `.preferred`: the preferred NaN, not Vellvm's (`ext_det_iff`). -/
theorem l_fpext_payload_zero (s : StG H) :
    ¬ ResultRel.Strict PtrMap.empty dtD (Equiv.Differences.D0011Conv.vExt 0x7FC00001#32)
      (Equiv.Differences.D0011Conv.extL FVM.Orc.zero s 0x7FC00001#32) := by
  rw [Equiv.Differences.D0011Conv.ext_det_iff s _ (by decide)]; decide

theorem castNaN_trunc (nd : LLVM2Lean.IR.NanDefault) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) :
    ∀ c ∈ (castNaN nd .double .float x).cands, c ∈ truncCands :=
  all_mem (by rcases hx with rfl | rfl <;> cases nd <;> decide)

theorem castNaN_trunc_v (nd : LLVM2Lean.IR.NanDefault) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) :
    0x7FC00001#32 ∈ (castNaN nd .double .float x).cands :=
  List.mem_of_elem_eq_true (by rcases hx with rfl | rfl <;> cases nd <;> decide)

theorem castNaN_trunc0 (nd : LLVM2Lean.IR.NanDefault) :
    ∀ c ∈ (castNaN nd .double .float 0x7FF8000000000123#64).cands, c ∈ truncCands0 :=
  all_mem (by cases nd <;> decide)

theorem castNaN_trunc0_v (nd : LLVM2Lean.IR.NanDefault) :
    0x7FC00000#32 ∈ (castNaN nd .double .float 0x7FF8000000000123#64).cands :=
  List.mem_of_elem_eq_true (by cases nd <;> decide)

/-- The `fptrunc` of `@fptrunc_payload` and `@fptrunc_discards_low_bits`: at every oracle, one of
`truncCands`. -/
theorem l_fptrunc_payload_cands (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) (o : FVM.Orc) (s : StG H) :
    ∃ c ∈ truncCands,
      runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) (.int 64 (.val x))) s
        = .ok (.int 32 (.val c)) := by
  have hn : Binary.is_nan 53 1024 (ofBits64 x) = true := by rcases hx with rfl | rfl <;> decide
  obtain ⟨c, hc, hr⟩ := (fptrunc_nan fp [] fl hnnan (ofBits64 x) hn s).2.2.1 o
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at hc hr
  exact ⟨c, castNaN_trunc _ x hx c hc, hr⟩

/-- Both: some oracle gives Vellvm's `0x7FC00001` (E3). -/
theorem l_fptrunc_payload_reach (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) (s : StG H) :
    ∃ o, runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) (.int 64 (.val x))) s
      = .ok (.int 32 (.val 0x7FC00001#32)) := by
  have hn : Binary.is_nan 53 1024 (ofBits64 x) = true := by rcases hx with rfl | rfl <;> decide
  have h := (fptrunc_nan fp [] fl hnnan (ofBits64 x) hn s).2.2.2.1
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at h
  exact (h _ (castNaN_trunc_v _ x hx)).2

/-- Mutation: no oracle rounds the dropped payload bit up (`0x7FC00002`). -/
theorem l_fptrunc_payload_not (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) (.int 64 (.val x))) s
      ≠ .ok (.int 32 (.val 0x7FC00002#32)) := by
  obtain ⟨c, hc, hr⟩ := l_fptrunc_payload_cands fp fl hnnan x hx o s
  rw [hr]; intro h; cases h; exact absurd (List.elem_iff.mpr hc) (by decide)

/-- D-0011 at `Orc.zero`, `.preferred`, for both: not Vellvm's value (`trunc_det_iff`). -/
theorem l_fptrunc_payload_zero (s : StG H) (x : BitVec 64)
    (hx : x = 0x7FF8000020000000#64 ∨ x = 0x7FF8000020000001#64) :
    ¬ ResultRel.Strict PtrMap.empty dtF (Equiv.Differences.D0011Conv.vTrunc x)
      (Equiv.Differences.D0011Conv.truncL FVM.Orc.zero s x) := by
  have hn : LLVM2Lean.IR.FP.isNaN .double x = true := by rcases hx with rfl | rfl <;> decide
  rw [Equiv.Differences.D0011Conv.trunc_det_iff s _ hn]
  rcases hx with rfl | rfl <;> decide

/-- `@fptrunc_payload_vanishes`'s `fptrunc`: at every oracle, a quiet NaN with an empty payload
(`truncCands0`), never the infinity `0x7F800000`. -/
theorem l_fptrunc_vanishes_cands (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (o : FVM.Orc)
    (s : StG H) : ∃ c ∈ truncCands0,
      runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float)
        (.int 64 (.val 0x7FF8000000000123#64))) s = .ok (.int 32 (.val c)) := by
  obtain ⟨c, hc, hr⟩ := (fptrunc_nan fp [] fl hnnan (ofBits64 0x7FF8000000000123#64) (by decide) s).2.2.1 o
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at hc hr
  exact ⟨c, castNaN_trunc0 _ c hc, hr⟩

/-- Some oracle gives Vellvm's `0x7FC00000` (E3). -/
theorem l_fptrunc_vanishes_reach (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (s : StG H) :
    ∃ o, runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float)
        (.int 64 (.val 0x7FF8000000000123#64))) s = .ok (.int 32 (.val 0x7FC00000#32)) := by
  have h := (fptrunc_nan fp [] fl hnnan (ofBits64 0x7FF8000000000123#64) (by decide) s).2.2.2.1
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at h
  exact (h _ (castNaN_trunc0_v _)).2

/-- Mutation: no oracle gives the infinity `0x7F800000`. -/
theorem l_fptrunc_vanishes_not (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false) (o : FVM.Orc)
    (s : StG H) :
    runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float)
        (.int 64 (.val 0x7FF8000000000123#64))) s ≠ .ok (.int 32 (.val 0x7F800000#32)) := by
  obtain ⟨c, hc, hr⟩ := l_fptrunc_vanishes_cands fp fl hnnan o s
  rw [hr]; intro h; cases h; exact absurd (List.elem_iff.mpr hc) (by decide)

/-- At `Orc.zero`, `.preferred`, this one agrees with Vellvm (`trunc_det_iff`'s payload-zero case). -/
theorem l_fptrunc_vanishes_zero (s : StG H) :
    ResultRel.Strict PtrMap.empty dtF (Equiv.Differences.D0011Conv.vTrunc 0x7FF8000000000123#64)
      (Equiv.Differences.D0011Conv.truncL FVM.Orc.zero s 0x7FF8000000000123#64) := by
  rw [Equiv.Differences.D0011Conv.trunc_det_iff s _ (by decide)]; decide

/-- The last `bitcast` of the `@fptrunc_*` functions, `float → i32`, keeps the bits at every oracle
(`bitcast_f2i32`), here on `0x7FC00001`. -/
theorem l_fptrunc_bc2 [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty (dtI 32)
      (bitcastE dtF (.DVALUE_Base (.DVALUE_Float (ofBits32 0x7FC00001#32))) (dtI 32))
      (runMG o (castVal .bitcast fl (.fp .float) (.int 32)
        (.int 32 (.val (toBits32 (ofBits32 0x7FC00001#32))))) s) :=
  bitcast_f2i32 _ fl _ _ (.float _) o s

/-- `@fpext_payload`'s last `bitcast`, `double → i64`, keeps the bits at every oracle
(`bitcast_f2i64`), here on the asserted `0x7FF8000020000000`. -/
theorem l_fpext_payload_bc2 [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty (dtI 64)
      (bitcastE dtD (.DVALUE_Base (.DVALUE_Double (ofBits64 0x7FF8000020000000#64))) (dtI 64))
      (runMG o (castVal .bitcast fl (.fp .double) (.int 64)
        (.int 64 (.val (toBits64 (ofBits64 0x7FF8000020000000#64))))) s) :=
  bitcast_f2i64 _ fl _ _ (.double _) o s

/-- The first `bitcast` of the `@fptrunc_*` functions, `i64 → double`, at every oracle
(`bitcast_i2f64`), here on `@fptrunc_payload`'s input `0x7FF8000020000000`. -/
theorem l_fptrunc_bc1 [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtD
      (bitcastE (dtI 64) (.DVALUE_Base (.DVALUE_I 64 (Integers.repr 64 9221120237577961472))) dtD)
      (runMG o (castVal .bitcast fl (.int 64) (.fp .double)
        (.int 64 (.val (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 9221120237577961472))))) s) :=
  bitcast_i2f64 _ fl _ _ (.int 64 _) o s

end L

end Equiv.Ops.FCastEx
