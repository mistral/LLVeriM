import Equiv.Ops.Float
import Equiv.Ops.FloatConv
import Vellvm.Semantics.Operations.Conversion
import Vellvm.Semantics.Implementations.ParamsV
import LLVM2Lean.IR.Sem.Operand

/-!
# `fpext`/`fptrunc` on a NaN (exact), and `bitcast` between `iN` and `float`/`double`

The rest of the FP conversions (`fpext`/`fptrunc` on non-NaN operands and their E3, `fptoui`/
`fptosi`, `uitofp`/`sitofp`) are stated in `Equiv/Ops/FloatConv.lean`. This file adds what
that one does not state: the exact NaN result of `fpext`/`fptrunc`, and `bitcast`.

**Vellvm.** `convert` (`Vellvm/Semantics/Operations/Conversion.lean:251`) is
`EOU_to_itree (convert_pure c t_from v t_to)` on a pure conversion (`convert_pure_eq`, by `rfl`),
and on `CONV_Bitcast` between `i32`/`float` or `i64`/`double` (different types, `dtyp_eqb = false`,
same `bit_sizeof`) `EOU_to_itree (bitcastE t_from v t_to)` (`convert_bitcast`), where `bitcastE` is
literally `convert`'s `dvalue_to_memory_bytes >>= memory_bytes_to_dvalue` block.
`fpext`/`fptrunc` are `float_to_double = Float.of_single` / `double_to_float = Float.to_single`
(`Floats.lean:320-322`); on a NaN, `of_single_nan` keeps the payload, shifted left by 29 and **not
quieted** (`Archi.float_of_single_preserves_sNaN = true`), and `to_single_nan` quiets it and drops
its 29 low bits (`Floats.lean:209-226`). Vellvm ignores the fast-math flags of both.

**LLVM2Lean.** `Inst.exec` runs `fcastVal fp op fl nneg src dst v` for `fpext`/`fptrunc`
(`LLVM2Lean/IR/Sem/Inst.lean:481`) and `provRes ρ sl (← castVal op fl src dst v)` for `bitcast`
(`:477`). `provRes` returns every non-pointer value unchanged (`provRes_int`), so the `bitcast`
statements are about `castVal .bitcast`, which is `bitcastLanesVal` between an integer and an FP type
(`IR/Sem/Operand.lean:289-319`). Both are run at an oracle by `runMG` (`Equiv/Ops/MG.lean`).

Values are related by `ValRel`, results by `ResultRel.Strict` (`Equiv/Ops/Result.lean`).

## Statements

* `fpext_nan`, `fptrunc_nan` (**exact NaN statement**), on a NaN operand, LLVM2Lean flags `fl`
  with `nnan = false` (with `nnan` the result is poison: D-0034); `nsz` and `ninf` are allowed, they
  are inert on a NaN operand (`fpcastCands_nan_fl`). Vellvm's NaN is `convNaN` of the operand
  (`fpext`: unquieted) or `convNaN ||| quietMask` (`fptrunc`: quieted, LLVM's `APFloat` NaN). At
  every oracle LLVM2Lean returns one of the candidates of `castNaN fp.nan`; each candidate is a NaN
  that some oracle reaches; Vellvm's NaN is one of them. At `Orc.zero` with `.preferred` the two
  generally differ: this is D-0011 (both-allowed), characterised in
  `Equiv/Differences/D0011Conv.lean` (`ext_det_iff`, `trunc_det_iff`). E3 for every operand, NaN
  included, is `fpext_reach`/`fptrunc_reach` in `Equiv/Ops/FloatConv.lean`;
  these exact statements add the full candidate set and its reachability.
* `bitcast_i2f64`, `bitcast_f2i64`, `bitcast_i2f32`, `bitcast_f2i32` (**E1**): `bitcast` between
  `i64` and `double`, `i32` and `float`, both directions, any flags, at every oracle: the same bits,
  NaN payloads included, poison to poison.

## Scope

* `half`, `bfloat`, `fp128`, `x86_fp80`: Vellvm has no values of these formats.
* Vectors (`convert_pure`/`bitcast` on `DTYPE_Vector`).
* A `bitcast` to the same type is `pure v` on both sides and not stated here; `bitcast` between
  pointers or to/from byte types is outside this file.
* `float` literals are `Equiv/Ops/FloatLit.lean`.

Status: proved, axioms `propext`, `Classical.choice`, `Quot.sound` only. Examples and mutations are in
section `Examples`.

Names: `Z`, `positive` are Rocq's; no broad `open`.
-/

namespace Equiv.Ops.FCast

open Equiv.Bridge
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops (runMG)
open Equiv.Ops.FOps (dtD dtF)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (fast_math pure_conversion)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.EOU (EOU)
open Vellvm.Semantics.Operations.Conversion (convert convert_pure float_to_double double_to_float)
open LLVM2Lean.IR (MG StG LHeap Who Outcome Val PVal FpCfg FFlags FTy FCastOp fcastVal castVal
  CastFlags)

attribute [local instance] IPZ IPZTheory

/-- Vellvm's parameters, as `TopLevel.interpreter` uses them. -/
local instance : Vellvm.Semantics.Interfaces.Params.Params := @ParamsV IPZ IPZTheory

/-- Vellvm's `iN`. -/
abbrev dtI (sz : positive) : dtyp := .DTYPE_Base (.DTYPE_I sz)

/-- LLVM2Lean's NaN result of `fpext`/`fptrunc` from `s` to `d` on the NaN `x`
(`FP.fpcast`'s `ofCore` on `.notANumber`). -/
abbrev castNaN (nd : LLVM2Lean.IR.NanDefault) (s d : FTy) (x : BitVec s.width) :
    LLVM2Lean.IR.FP.Res d.width :=
  LLVM2Lean.IR.FP.nanRes nd d [LLVM2Lean.IR.FP.convNaN s d x]
    (LLVM2Lean.IR.FP.convNaN s d x ||| LLVM2Lean.IR.FP.quietMask d)

/-- Vellvm's `bitcast` between two different types of the same bit size (`convert`'s
`CONV_Bitcast` branch): the bytes of the value read back at the other type. -/
def bitcastE (t_from : dtyp) (v : dvalue) (t_to : dtyp) : EOU dvalue := do
  let bytes ← Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t_from v none
  Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bytes t_to

namespace Proofs

/-! ### NaN candidates -/

theorem isInf_of_isNaN (f : FTy) (c : BitVec f.width) (h : LLVM2Lean.IR.FP.isNaN f c = true) :
    LLVM2Lean.IR.FP.isInf f c = false := by
  unfold LLVM2Lean.IR.FP.isNaN FVM.IEEEFloat.isNaN at h
  unfold LLVM2Lean.IR.FP.isInf FVM.IEEEFloat.isInf
  generalize FVM.IEEEFloat.fracField _ _ = r at h ⊢
  generalize FVM.IEEEFloat.expField _ _ = e at h ⊢
  cases he : (e == -1) <;> simp_all

theorem isZero_of_isNaN (f : FTy) (c : BitVec f.width) (h : LLVM2Lean.IR.FP.isNaN f c = true) :
    LLVM2Lean.IR.FP.isZero f c = false := by
  unfold LLVM2Lean.IR.FP.isNaN FVM.IEEEFloat.isNaN at h
  unfold LLVM2Lean.IR.FP.isZero FVM.IEEEFloat.isZero
  generalize FVM.IEEEFloat.fracField _ _ = r at h ⊢
  generalize FVM.IEEEFloat.expField _ _ = e at h ⊢
  cases he : (e == 0) <;> simp_all

/-- On a NaN operand, without `nnan`, the candidates of `fpext`/`fptrunc` are those of `castNaN`
(`nsz` and `ninf` are inert: the operand is not a zero, no candidate is an infinity). -/
theorem fpcastCands_nan_fl (nd : LLVM2Lean.IR.NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (s d : FTy) (x : BitVec s.width) (hn : LLVM2Lean.IR.FP.isNaN s x = true) :
    LLVM2Lean.IR.fpcastCands nd fl s d x = (castNaN nd s d x).cands.eraseDups := by
  have hz := isZero_of_isNaN s x hn
  have hi := isInf_of_isNaN s x hn
  have hinf : ((castNaN nd s d x).cands.any (LLVM2Lean.IR.FP.isInf d)) = false := by
    rw [List.any_eq_false]
    intro c hc
    rw [isInf_of_isNaN d c (LLVM2Lean.IR.FP.isNaN_of_mem_nanRes hc)]; simp
  simp only [LLVM2Lean.IR.fpcastCands, LLVM2Lean.IR.flagCands, LLVM2Lean.IR.nszOpd, hz, hi, hnnan,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, ite_false, Bool.false_eq_true,
    List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [Equiv.Differences.D0011Conv.fpcast_nan nd s d x hn]
  simp only [hinf, Bool.and_false, Bool.false_eq_true, ite_false]

theorem pickRes_eraseDups {w : Nat} {cs : List (BitVec w)} (hne : cs ≠ []) {p : PVal w}
    (h : Equiv.Ops.PickRes cs.eraseDups p) : ∃ c ∈ cs, p = .val c := by
  rcases h with ⟨h, _⟩ | ⟨c, hc, rfl⟩
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
    have hm := List.mem_eraseDups.2 hc
    rw [h] at hm; cases hm
  · exact ⟨c, List.mem_eraseDups.1 hc, rfl⟩

open Vellvm.Semantics.Implementations.Sizeof in
theorem bs (b : dtyp_base) :
    Vellvm.Semantics.Interfaces.Sizeof.bit_sizeof_dtyp (.DTYPE_Base b) = Bit_sizeof_dtyp_base b := by
  show Bit_sizeof_dtyp _ = _
  rw [Bit_sizeof_dtyp]

section Bitcast
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues (BYTE_I)
open Equiv.Bridge.Int (toBV ofBV toBV_inj toBV_repr toBV_ofBV ofBV_toBV unsigned_toInt unsigned_repr_toInt toBV_add toBV_shl toBV_modu toBV_shru)

def czz : List Z → Int
  | [] => 0
  | z :: zs => z.toInt + czz zs * 256

theorem concat_Z_toInt (zs : List Z) : (concat_bytes_Z zs).toInt = czz zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    show (z + Z.shiftl (concat_bytes_Z zs) 8).toInt = _
    rw [Z.toInt_add', Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide), ih, Int.shiftLeft_eq]
    rfl

theorem ebz (u : Z) (hu : 0 ≤ u.toInt) (i : Nat) :
    (Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8)
      (extract_byte_Z u (N.ofNat i)))).toInt = ((u.toInt.toNat / 2 ^ (8 * i) % 256 : Nat) : Int) := by
  have h8 : Z.toInt 8 = 8 := rfl
  have h256 : Z.toInt 256 = 256 := rfl
  have hsh : 0 ≤ (Z.of_N (N.ofNat i) * 8).toInt := by
    rw [Z.toInt_mul', Z.toInt_of_N, h8]; omega
  show (Integers.unsigned 8 (Integers.repr 8 (Z.modulo (Z.shiftr u (Z.of_N (N.ofNat i) * 8)) 256))).toInt = _
  rw [unsigned_repr_toInt, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [h256]; omega),
    Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _ hsh]
  rw [Z.toInt_mul', Z.toInt_of_N, Equiv.Bridge.Num.N_toNat_ofNat, h8, h256, Int.shiftRight_eq_div_pow]
  have h2 : ((2:Int) ^ (8:positive).toNat) = 256 := by decide
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hu
  rw [hn]
  simp only [Int.toNat_natCast]
  have e : ((i:Int) * 8).toNat = 8 * i := by omega
  rw [e]
  rw [h2, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  rw [Int.natCast_emod, Int.natCast_ediv]; rfl
def cz : List Z → Int
  | [] => 0
  | z :: zs => z.toInt + cz zs * 256

theorem concat_vint_toBV (sz : positive) (h8 : 8 < sz.toNat) (zs : List Z) :
    toBV sz (concat_bytes_Z_vint (I := Integers.bit_int sz) zs) = BitVec.ofInt sz.toNat (cz zs) := by
  unfold concat_bytes_Z_vint
  induction zs with
  | nil => show toBV sz (Integers.repr sz 0) = _; rw [toBV_repr]; rfl
  | cons z zs ih =>
    show toBV sz (Integers.add sz (Integers.repr sz z) (Integers.shl sz (concat_bytes_vint (zs.map _)) (Integers.repr sz 8))) = _
    rw [toBV_add, toBV_shl, ih, toBV_repr, toBV_repr]
    simp only [cz]
    have : (BitVec.ofInt sz.toNat (Z.toInt 8)).toNat = 8 := by
      rw [BitVec.toNat_ofInt]; show ((8 : Int) % _).toNat = 8
      rw [Int.emod_eq_of_lt (by decide)]; rfl
      have : (2:Int)^9 ≤ 2 ^ sz.toNat := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) h8
        exact_mod_cast this
      push_cast; omega
    rw [this, BitVec.shiftLeft_eq_mul_twoPow]
    have h256 : BitVec.twoPow sz.toNat 8 = BitVec.ofInt sz.toNat 256 := by
      apply BitVec.eq_of_toNat_eq
      have h9 := Nat.pow_le_pow_right (n := 2) (by decide) h8
      rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt, Nat.mod_eq_of_lt (by omega),
        Int.emod_eq_of_lt (by decide) (by
          have : ((2 ^ sz.toNat : Nat) : Int) = 2 ^ sz.toNat := by push_cast; rfl
          omega)]
      rfl
    rw [h256, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

theorem ebv (sz : positive) (h8 : 8 < sz.toNat) (x : Integers.bit_int sz) (i : Nat) (hi : 8 * i < sz.toNat) :
    (Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8)
      (extract_byte_vint x (N.ofNat i)))).toInt = ((toBV sz x).toNat / 2 ^ (8 * i) % 256 : Nat) := by
  show (Integers.unsigned 8 (Integers.repr 8 (Integers.unsigned sz (Integers.modu sz
    (Integers.shru sz x (Integers.repr sz (Z.of_N (N.ofNat i) * 8))) (Integers.repr sz 256))))).toInt = _
  rw [unsigned_repr_toInt, unsigned_toInt, toBV_modu, toBV_shru, toBV_repr, toBV_repr]
  have hp : sz.toNat < 2 ^ sz.toNat := Nat.lt_two_pow_self
  have h9 := Nat.pow_le_pow_right (n := 2) (by decide) h8
  have hc : ∀ n : Nat, n < 2 ^ sz.toNat → (BitVec.ofInt sz.toNat (n : Int)).toNat = n := by
    intro n hn; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have e1 : (Z.of_N (N.ofNat i) * 8 : Z).toInt = ((8 * i : Nat) : Int) := by
    rw [Z.toInt_mul', Z.toInt_of_N, Equiv.Bridge.Num.N_toNat_ofNat]; push_cast; rw [Int.mul_comm]; rfl
  have e2 : (256 : Z).toInt = ((256 : Nat) : Int) := rfl
  rw [e1, e2, hc _ (by omega)]
  rw [BitVec.umod_eq, BitVec.toNat_umod, BitVec.toNat_ushiftRight, hc _ (by omega), Nat.shiftRight_eq_div_pow]
  have : (toBV sz x).toNat / 2 ^ (8 * i) % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [show (2 : Int) ^ positive.toNat 8 = 256 from rfl]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
open Vellvm.Semantics.Implementations.Sizeof in
theorem ss64 : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (dtI 64) = 8 := by
  show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
open Vellvm.Semantics.Implementations.Sizeof in
theorem ssD : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp dtD = 8 := by
  show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
def eb (x : Integers.bit_int 64) (i : N) : Z :=
  Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8) (extract_byte_vint x i))

theorem reasm64 (n : Nat) (h : n < 2 ^ 64) :
    ((n / 2 ^ (8*0) % 256 : Nat) : Int) + (((n / 2 ^ (8*1) % 256 : Nat) : Int) + (((n / 2 ^ (8*2) % 256 : Nat) : Int) +
      (((n / 2 ^ (8*3) % 256 : Nat) : Int) + (((n / 2 ^ (8*4) % 256 : Nat) : Int) + (((n / 2 ^ (8*5) % 256 : Nat) : Int) +
      (((n / 2 ^ (8*6) % 256 : Nat) : Int) + (((n / 2 ^ (8*7) % 256 : Nat) : Int) + 0 * 256) * 256) * 256) * 256) * 256) * 256) * 256) * 256
      = (n : Int) := by
  have : n / 2 ^ (8*0) % 256 + 256 * (n / 2 ^ (8*1) % 256 + 256 * (n / 2 ^ (8*2) % 256 + 256 * (n / 2 ^ (8*3) % 256
      + 256 * (n / 2 ^ (8*4) % 256 + 256 * (n / 2 ^ (8*5) % 256 + 256 * (n / 2 ^ (8*6) % 256
      + 256 * (n / 2 ^ (8*7) % 256))))))) = n := by
    simp only [show 8*0 = 0 from rfl, show 8*1 = 8 from rfl, show 8*2 = 16 from rfl, show 8*3 = 24 from rfl,
      show 8*4 = 32 from rfl, show 8*5 = 40 from rfl, show 8*6 = 48 from rfl, show 8*7 = 56 from rfl] at *
    simp only [show (2:Nat)^0 = 1 from rfl, show (2:Nat)^8 = 256 from rfl, show (2:Nat)^16 = 65536 from rfl,
      show (2:Nat)^24 = 16777216 from rfl, show (2:Nat)^32 = 4294967296 from rfl, show (2:Nat)^40 = 1099511627776 from rfl,
      show (2:Nat)^48 = 281474976710656 from rfl, show (2:Nat)^56 = 72057594037927936 from rfl,
      show (2:Nat)^64 = 18446744073709551616 from rfl] at *
    omega
  omega

theorem i2f64 (x : Integers.bit_int 64) :
    bitcastE (dtI 64) (.DVALUE_Base (.DVALUE_I 64 x)) dtD
      = .raise_ret (Vellvm.Semantics.DynamicValues.DVALUE_Base (.DVALUE_Double (Floats.Float.of_bits x))) := by
  have key : concat_bytes_Z_vint (I := Integers.bit_int 64)
      [eb x 0, eb x 1, eb x 2, eb x 3, eb x 4, eb x 5, eb x 6, eb x 7] = x := by
    apply (toBV_inj 64).1
    rw [concat_vint_toBV 64 (by decide)]
    have e := fun i (hi : 8 * i < 64) => ebv 64 (by decide) x i hi
    simp only [eb]
    rw [show (0:N) = N.ofNat 0 from rfl, show (1:N) = N.ofNat 1 from rfl, show (2:N) = N.ofNat 2 from rfl,
      show (3:N) = N.ofNat 3 from rfl, show (4:N) = N.ofNat 4 from rfl, show (5:N) = N.ofNat 5 from rfl,
      show (6:N) = N.ofNat 6 from rfl, show (7:N) = N.ofNat 7 from rfl]
    simp only [cz, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide)]
    rw [reasm64 _ (toBV 64 x).isLt]
    simp
  conv => rhs; rw [← key]
  simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, ss64,
    accumulate_padding]
  simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 8 0 [] = [f 7, f 6, f 5, f 4, f 3, f 2, f 1, f 0] from fun f => rfl]
  simp only [memory_bytes_to_dvalue, ssD, memory_bytes_to_dvalue_base, memory_byte_of_dvalue_bv]
  rfl

def fb (d : Floats.float) : Integers.bit_int 64 :=
  Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 64) (concat_bytes_Z ((List.range 8).map fun i => Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8)
         (extract_byte_Z (Vellvm.Semantics.VellvmIntegers.unsigned (Floats.Float.to_bits d)) (N.ofNat i)))))

theorem fb_toBV (d : Floats.float) : (toBV 64 (fb d) : BitVec 64) = Equiv.Bridge.Float.toBits64 d := by
  show toBV 64 (Integers.repr 64 _) = _
  rw [toBV_repr, concat_Z_toInt]
  have hu : (Vellvm.Semantics.VellvmIntegers.unsigned (I := Integers.bit_int 64) (Floats.Float.to_bits d)).toInt
      = ((Equiv.Bridge.Float.toBits64 d).toNat : Int) := by
    show (Integers.unsigned 64 _).toInt = _
    rw [unsigned_toInt, Equiv.Bridge.Float.toBV_Float_to_bits]; rfl
  have e := fun i => ebz _ (by rw [hu]; omega) i
  simp only [List.range, List.range.loop, List.map, czz, e, hu, Int.toNat_natCast]
  rw [reasm64 _ (Equiv.Bridge.Float.toBits64 d).isLt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have : (Equiv.Bridge.Float.toBits64 d).toNat < 18446744073709551616 := (Equiv.Bridge.Float.toBits64 d).isLt
  have h2 : ((2 ^ positive.toNat 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]; rfl

theorem f2i64 (d : Floats.float) :
    bitcastE dtD (.DVALUE_Base (.DVALUE_Double d)) (dtI 64)
      = .raise_ret (Vellvm.Semantics.DynamicValues.DVALUE_Base (.DVALUE_I 64 (fb d))) := by
  simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, ssD,
    accumulate_padding]
  simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 8 0 [] = [f 7, f 6, f 5, f 4, f 3, f 2, f 1, f 0] from fun f => rfl]
  simp only [memory_bytes_to_dvalue, ss64, memory_bytes_to_dvalue_base, memory_bytes_to_int]
  rfl

open Equiv.Ops LLVM2Lean.IR in
theorem llbc {H : Type} [LHeap H] [Who] (n : Nat) (sd dd : Ty) (fl : CastFlags) (b : PVal n) (o : FVM.Orc) (s : StG H)
    (hc : (sd = .int 64 ∧ dd = .fp .double ∧ n = 64) ∨ (sd = .fp .double ∧ dd = .int 64 ∧ n = 64) ∨
      (sd = .int 32 ∧ dd = .fp .float ∧ n = 32) ∨ (sd = .fp .float ∧ dd = .int 32 ∧ n = 32)) :
    runMG o (castVal .bitcast fl sd dd (.int n b)) s = .ok (.int n b) := by
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases b <;>
  first | rfl | (simp only [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes, FTy.width, Val.bitLanes, Val.asInt_int]
                 simp [List.zipIdx, runMG])





open Vellvm.Semantics.Implementations.Sizeof in
theorem ss32 : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (dtI 32) = 4 := by
  show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
open Vellvm.Semantics.Implementations.Sizeof in
theorem ssF : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp dtF = 4 := by
  show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl

def eb32 (x : Integers.bit_int 32) (i : N) : Z :=
  Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8) (extract_byte_vint x i))

theorem reasm32 (n : Nat) (h : n < 2 ^ 32) :
    ((n / 2 ^ (8*0) % 256 : Nat) : Int) + (((n / 2 ^ (8*1) % 256 : Nat) : Int) + (((n / 2 ^ (8*2) % 256 : Nat) : Int) +
      (((n / 2 ^ (8*3) % 256 : Nat) : Int) + 0 * 256) * 256) * 256) * 256 = (n : Int) := by
  have : n / 2 ^ (8*0) % 256 + 256 * (n / 2 ^ (8*1) % 256 + 256 * (n / 2 ^ (8*2) % 256 + 256 * (n / 2 ^ (8*3) % 256))) = n := by
    simp only [show 8*0 = 0 from rfl, show 8*1 = 8 from rfl, show 8*2 = 16 from rfl, show 8*3 = 24 from rfl] at *
    simp only [show (2:Nat)^0 = 1 from rfl, show (2:Nat)^8 = 256 from rfl, show (2:Nat)^16 = 65536 from rfl,
      show (2:Nat)^24 = 16777216 from rfl, show (2:Nat)^32 = 4294967296 from rfl] at *
    omega
  omega

theorem i2f32 (x : Integers.bit_int 32) :
    bitcastE (dtI 32) (.DVALUE_Base (.DVALUE_I 32 x)) dtF
      = .raise_ret (Vellvm.Semantics.DynamicValues.DVALUE_Base (.DVALUE_Float (Floats.Float32.of_bits x))) := by
  have key : concat_bytes_Z_vint (I := Integers.bit_int 32) [eb32 x 0, eb32 x 1, eb32 x 2, eb32 x 3] = x := by
    apply (toBV_inj 32).1
    rw [concat_vint_toBV 32 (by decide)]
    have e := fun i (hi : 8 * i < 32) => ebv 32 (by decide) x i hi
    simp only [eb32]
    rw [show (0:N) = N.ofNat 0 from rfl, show (1:N) = N.ofNat 1 from rfl, show (2:N) = N.ofNat 2 from rfl,
      show (3:N) = N.ofNat 3 from rfl]
    simp only [cz, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    rw [reasm32 _ (toBV 32 x).isLt]
    simp
  conv => rhs; rw [← key]
  simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, ss32,
    accumulate_padding]
  simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 4 0 [] = [f 3, f 2, f 1, f 0] from fun f => rfl]
  simp only [memory_bytes_to_dvalue, ssF, memory_bytes_to_dvalue_base, memory_byte_of_dvalue_bv]
  rfl

def fb32 (d : Floats.float32) : Integers.bit_int 32 :=
  Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 32) (concat_bytes_Z ((List.range 4).map fun i => Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Semantics.VellvmIntegers.repr (I := Integers.bit_int 8)
         (extract_byte_Z (Vellvm.Semantics.VellvmIntegers.unsigned (Floats.Float32.to_bits d)) (N.ofNat i)))))

theorem fb32_toBV (d : Floats.float32) : (toBV 32 (fb32 d) : BitVec 32) = Equiv.Bridge.Float.toBits32 d := by
  show toBV 32 (Integers.repr 32 _) = _
  rw [toBV_repr, concat_Z_toInt]
  have hu : (Vellvm.Semantics.VellvmIntegers.unsigned (I := Integers.bit_int 32) (Floats.Float32.to_bits d)).toInt
      = ((Equiv.Bridge.Float.toBits32 d).toNat : Int) := by
    show (Integers.unsigned 32 _).toInt = _
    rw [unsigned_toInt, Equiv.Bridge.Float.toBV_Float32_to_bits]; rfl
  have e := fun i => ebz _ (by rw [hu]; omega) i
  simp only [List.range, List.range.loop, List.map, czz, e, hu, Int.toNat_natCast]
  rw [reasm32 _ (Equiv.Bridge.Float.toBits32 d).isLt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have : (Equiv.Bridge.Float.toBits32 d).toNat < 4294967296 := (Equiv.Bridge.Float.toBits32 d).isLt
  have h2 : ((2 ^ positive.toNat 32 : Nat) : Int) = 4294967296 := by decide
  rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]; rfl

theorem f2i32 (d : Floats.float32) :
    bitcastE dtF (.DVALUE_Base (.DVALUE_Float d)) (dtI 32)
      = .raise_ret (Vellvm.Semantics.DynamicValues.DVALUE_Base (.DVALUE_I 32 (fb32 d))) := by
  simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, ssF,
    accumulate_padding]
  simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 4 0 [] = [f 3, f 2, f 1, f 0] from fun f => rfl]
  simp only [memory_bytes_to_dvalue, ss32, memory_bytes_to_dvalue_base, memory_bytes_to_int]
  rfl

end Bitcast

end Proofs

/-- `provRes` (the `inttoptr` provenance step `Inst.exec` runs after every `cast`) is the identity
on a non-pointer value, so `castVal` is the whole of a scalar `bitcast`. -/
theorem provRes_int {H : Type} [LHeap H] [Who] (ρ : LLVM2Lean.IR.Env) (sl : LLVM2Lean.IR.I2PSlice)
    (n : Nat) (b : PVal n) :
    LLVM2Lean.IR.provRes (H := H) ρ sl (.int n b) = pure (.int n b) := by
  unfold LLVM2Lean.IR.provRes; split <;> first | rfl | contradiction

section Vellvm

/-- `convert` on a pure conversion is `convert_pure`. -/
theorem convert_pure_eq (c : pure_conversion) (t₁ : dtyp) (v : dvalue) (t₂ : dtyp) :
    convert (.CONV_Pure c) t₁ v t₂ = Vellvm.Semantics.LLVMEvents.EOU_to_itree (convert_pure c t₁ v t₂) :=
  rfl

/-- `convert` on `bitcast` between `i32` and `float`, `i64` and `double` (either way) is `bitcastE`. -/
theorem convert_bitcast (t₁ t₂ : dtyp)
    (h : (t₁ = dtI 32 ∧ t₂ = dtF) ∨ (t₁ = dtF ∧ t₂ = dtI 32) ∨ (t₁ = dtI 64 ∧ t₂ = dtD) ∨
      (t₁ = dtD ∧ t₂ = dtI 64)) (v : dvalue) :
    convert .CONV_Bitcast t₁ v t₂ = Vellvm.Semantics.LLVMEvents.EOU_to_itree (bitcastE t₁ v t₂) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [convert, dtI, dtF, dtD, Proofs.bs]
    rfl

end Vellvm

section Ops
variable {H : Type} [LHeap H]

/-! ## `fpext`, `fptrunc` on a NaN -/

/-- **Exact NaN statement, `fpext`.** Vellvm's NaN is `convNaN` (payload moved up, not quieted); at
every oracle LLVM2Lean returns a candidate of `castNaN`; every candidate is a NaN reached by some
oracle; Vellvm's is one of them. LLVM2Lean flags without `nnan` (D-0034); Vellvm ignores `vfl`.
E3 for every operand: `FConv.fpext_reach`; D-0011 at `Orc.zero`: `D0011Conv.ext_det_iff`. -/
theorem fpext_nan (fp : FpCfg) (vfl : List fast_math) (fl : FFlags) (hnnan : fl.nnan = false)
    (f : Bits.binary32) (hf : Binary.is_nan 24 128 f = true) (s : StG H) :
    convert_pure (.Fpext vfl) dtF (.DVALUE_Base (.DVALUE_Float f)) dtD
      = .raise_ret (.DVALUE_Base (.DVALUE_Double (float_to_double f))) ∧
    toBits64 (float_to_double f) = LLVM2Lean.IR.FP.convNaN .float .double (toBits32 f) ∧
    (∀ o, ∃ c ∈ (castNaN fp.nan .float .double (toBits32 f)).cands,
      runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) (.int 32 (.val (toBits32 f)))) s
        = .ok (.int 64 (.val c))) ∧
    (∀ c ∈ (castNaN fp.nan .float .double (toBits32 f)).cands,
      LLVM2Lean.IR.FP.isNaN .double c = true ∧
      ∃ o, runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) (.int 32 (.val (toBits32 f)))) s
        = .ok (.int 64 (.val c))) ∧
    toBits64 (float_to_double f) ∈ (castNaN fp.nan .float .double (toBits32 f)).cands := by
  have hn : LLVM2Lean.IR.FP.isNaN .float (toBits32 f) = true := by
    erw [Equiv.Bridge.Float.isNaN_toBits32]; exact hf
  have hc := Proofs.fpcastCands_nan_fl fp.nan fl hnnan .float .double (toBits32 f) hn
  obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vExt_nan (toBits32 f) hn
  have hgf : g = float_to_double f := by
    simp only [Equiv.Differences.D0011Conv.vExt, Equiv.Bridge.Float.ofBits32_toBits32] at hg
    cases hg; rfl
  subst hgf
  refine ⟨rfl, hb, ?_, ?_, ?_⟩
  · intro o
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fcastVal_fp_mem (H := H) fp .fpext (.inr rfl) fl false .float .double
      rfl rfl (.val (toBits32 f)) o s
    simp only [Equiv.Ops.fpcastCandsP] at hp
    rw [hc] at hp
    obtain ⟨c, hcm, rfl⟩ := Proofs.pickRes_eraseDups (LLVM2Lean.IR.FP.Res.cands_ne_nil _) hp
    exact ⟨c, hcm, hr⟩
  · intro c hcm
    refine ⟨LLVM2Lean.IR.FP.isNaN_of_mem_nanRes hcm, ?_⟩
    exact Equiv.Ops.fcastVal_fp_reach (H := H) fp .fpext (.inr rfl) fl false .float .double rfl rfl
      (.val (toBits32 f)) s (p := .val c)
      (.inr ⟨c, by simp only [Equiv.Ops.fpcastCandsP]; rw [hc]; exact List.mem_eraseDups.2 hcm, rfl⟩)
  · rw [hb]
    have := Equiv.Ops.FConv.nan_mem_any fp.nan .float .double _ hn (by decide)
      (Equiv.Differences.D0011Conv.ext_mem _ hn)
    rwa [Equiv.Differences.D0011Conv.fpcast_nan _ _ _ _ hn] at this

/-- **Exact NaN statement, `fptrunc`.** Vellvm's NaN is `convNaN ||| quietMask` (payload's high
bits, quieted); the rest as `fpext_nan`. E3 for every operand: `FConv.fptrunc_reach`; D-0011
at `Orc.zero`: `D0011Conv.trunc_det_iff`. -/
theorem fptrunc_nan (fp : FpCfg) (vfl : List fast_math) (fl : FFlags) (hnnan : fl.nnan = false)
    (f : Bits.binary64) (hf : Binary.is_nan 53 1024 f = true) (s : StG H) :
    convert_pure (.Fptrunc vfl) dtD (.DVALUE_Base (.DVALUE_Double f)) dtF
      = .raise_ret (.DVALUE_Base (.DVALUE_Float (double_to_float f))) ∧
    toBits32 (double_to_float f)
      = LLVM2Lean.IR.FP.convNaN .double .float (toBits64 f) ||| LLVM2Lean.IR.FP.quietMask .float ∧
    (∀ o, ∃ c ∈ (castNaN fp.nan .double .float (toBits64 f)).cands,
      runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) (.int 64 (.val (toBits64 f)))) s
        = .ok (.int 32 (.val c))) ∧
    (∀ c ∈ (castNaN fp.nan .double .float (toBits64 f)).cands,
      LLVM2Lean.IR.FP.isNaN .float c = true ∧
      ∃ o, runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) (.int 64 (.val (toBits64 f)))) s
        = .ok (.int 32 (.val c))) ∧
    toBits32 (double_to_float f) ∈ (castNaN fp.nan .double .float (toBits64 f)).cands := by
  have hn : LLVM2Lean.IR.FP.isNaN .double (toBits64 f) = true := by
    erw [Equiv.Bridge.Float.isNaN_toBits64]; exact hf
  have hc := Proofs.fpcastCands_nan_fl fp.nan fl hnnan .double .float (toBits64 f) hn
  obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vTrunc_nan (toBits64 f) hn
  have hgf : g = double_to_float f := by
    simp only [Equiv.Differences.D0011Conv.vTrunc, Equiv.Bridge.Float.ofBits64_toBits64] at hg
    cases hg; rfl
  subst hgf
  refine ⟨rfl, hb, ?_, ?_, ?_⟩
  · intro o
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fcastVal_fp_mem (H := H) fp .fptrunc (.inl rfl) fl false .double .float
      rfl rfl (.val (toBits64 f)) o s
    simp only [Equiv.Ops.fpcastCandsP] at hp
    rw [hc] at hp
    obtain ⟨c, hcm, rfl⟩ := Proofs.pickRes_eraseDups (LLVM2Lean.IR.FP.Res.cands_ne_nil _) hp
    exact ⟨c, hcm, hr⟩
  · intro c hcm
    refine ⟨LLVM2Lean.IR.FP.isNaN_of_mem_nanRes hcm, ?_⟩
    exact Equiv.Ops.fcastVal_fp_reach (H := H) fp .fptrunc (.inl rfl) fl false .double .float rfl rfl
      (.val (toBits64 f)) s (p := .val c)
      (.inr ⟨c, by simp only [Equiv.Ops.fpcastCandsP]; rw [hc]; exact List.mem_eraseDups.2 hcm, rfl⟩)
  · rw [hb]
    have := Equiv.Ops.FConv.nan_mem_any fp.nan .double .float _ hn (by decide)
      (Equiv.Differences.D0011Conv.trunc_mem _ hn)
    rwa [Equiv.Differences.D0011Conv.fpcast_nan _ _ _ _ hn] at this

/-! ## `bitcast` -/

variable [Who]
open Vellvm.Semantics.MemoryBytes
open Equiv.Bridge.Int (toBV ofBV_toBV)

/-- **E1, `bitcast i64 → double`**, NaN payloads included, poison to poison. Stated on `bitcastE`;
`convert_bitcast` links it to Vellvm's `convert .CONV_Bitcast`. -/
theorem bitcast_i2f64 (ι : PtrMap) (fl : CastFlags) (v : dvalue) (x : Val) (h : ValRel ι (dtI 64) v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtD (bitcastE (dtI 64) v dtD)
      (runMG o (castVal .bitcast fl (.int 64) (.fp .double) x) s) := by
  cases h with
  | int _ x =>
    rw [Proofs.i2f64]
    erw [Proofs.llbc 64 _ _ fl _ o s (.inl ⟨rfl, rfl, rfl⟩)]
    refine .val _ _ ?_
    have e : (toBV 64 x : BitVec 64) = Equiv.Bridge.Float.toBits64 (Floats.Float.of_bits x) := by
      have h1 := Equiv.Bridge.Float.Float_of_bits_ofBV (toBV 64 x)
      rw [ofBV_toBV] at h1
      rw [h1]; exact (Equiv.Bridge.Float.toBits64_ofBits64 _).symm
    rw [e]; exact .double _
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht
    rw [show bitcastE (dtI 64) (.DVALUE_Base .DVALUE_Poison) dtD = .raise_ret (.DVALUE_Base .DVALUE_Poison) by
      simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, Proofs.ss64, accumulate_padding]
      simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 8 0 [] = [f 7, f 6, f 5, f 4, f 3, f 2, f 1, f 0] from fun f => rfl]
      simp only [memory_bytes_to_dvalue, Proofs.ssD, memory_bytes_to_dvalue_base]; rfl]
    erw [Proofs.llbc 64 _ _ fl .poison o s (.inl ⟨rfl, rfl, rfl⟩)]
    exact .val _ _ (.poison _ (.fp .double) rfl)

/-- **E1, `bitcast double → i64`.** Stated on `bitcastE`; `convert_bitcast` links it to `convert`. -/
theorem bitcast_f2i64 (ι : PtrMap) (fl : CastFlags) (v : dvalue) (x : Val) (h : ValRel ι dtD v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtI 64) (bitcastE dtD v (dtI 64))
      (runMG o (castVal .bitcast fl (.fp .double) (.int 64) x) s) := by
  cases h with
  | double d =>
    rw [Proofs.f2i64]
    erw [Proofs.llbc 64 _ _ fl _ o s (.inr (.inl ⟨rfl, rfl, rfl⟩))]
    refine .val _ _ ?_
    have := Equiv.Bridge.ValRel.int (ι := ι) 64 (Proofs.fb d)
    rw [Proofs.fb_toBV] at this
    exact this
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [show bitcastE dtD (.DVALUE_Base .DVALUE_Poison) (dtI 64) = .raise_ret (.DVALUE_Base .DVALUE_Poison) by
      simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, Proofs.ssD, accumulate_padding]
      simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 8 0 [] = [f 7, f 6, f 5, f 4, f 3, f 2, f 1, f 0] from fun f => rfl]
      simp only [memory_bytes_to_dvalue, Proofs.ss64, memory_bytes_to_dvalue_base]; rfl]
    erw [Proofs.llbc 64 _ _ fl .poison o s (.inr (.inl ⟨rfl, rfl, rfl⟩))]
    exact .val _ _ (.poison _ (.int 64) rfl)

/-- **E1, `bitcast i32 → float`.** Stated on `bitcastE`; `convert_bitcast` links it to `convert`. -/
theorem bitcast_i2f32 (ι : PtrMap) (fl : CastFlags) (v : dvalue) (x : Val) (h : ValRel ι (dtI 32) v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtF (bitcastE (dtI 32) v dtF)
      (runMG o (castVal .bitcast fl (.int 32) (.fp .float) x) s) := by
  cases h with
  | int _ x =>
    rw [Proofs.i2f32]
    erw [Proofs.llbc 32 _ _ fl _ o s (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))]
    refine .val _ _ ?_
    have e : (toBV 32 x : BitVec 32) = Equiv.Bridge.Float.toBits32 (Floats.Float32.of_bits x) := by
      have h1 := Equiv.Bridge.Float.Float32_of_bits_ofBV (toBV 32 x)
      rw [ofBV_toBV] at h1
      rw [h1]; exact (Equiv.Bridge.Float.toBits32_ofBits32 _).symm
    rw [e]; exact .float _
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht
    rw [show bitcastE (dtI 32) (.DVALUE_Base .DVALUE_Poison) dtF = .raise_ret (.DVALUE_Base .DVALUE_Poison) by
      simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, Proofs.ss32, accumulate_padding]
      simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 4 0 [] = [f 3, f 2, f 1, f 0] from fun f => rfl]
      simp only [memory_bytes_to_dvalue, Proofs.ssF, memory_bytes_to_dvalue_base]; rfl]
    erw [Proofs.llbc 32 _ _ fl .poison o s (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))]
    exact .val _ _ (.poison _ (.fp .float) rfl)

/-- **E1, `bitcast float → i32`.** Stated on `bitcastE`; `convert_bitcast` links it to `convert`. -/
theorem bitcast_f2i32 (ι : PtrMap) (fl : CastFlags) (v : dvalue) (x : Val) (h : ValRel ι dtF v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtI 32) (bitcastE dtF v (dtI 32))
      (runMG o (castVal .bitcast fl (.fp .float) (.int 32) x) s) := by
  cases h with
  | float d =>
    rw [Proofs.f2i32]
    erw [Proofs.llbc 32 _ _ fl _ o s (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))]
    refine .val _ _ ?_
    have := Equiv.Bridge.ValRel.int (ι := ι) 32 (Proofs.fb32 d)
    rw [Proofs.fb32_toBV] at this
    exact this
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [show bitcastE dtF (.DVALUE_Base .DVALUE_Poison) (dtI 32) = .raise_ret (.DVALUE_Base .DVALUE_Poison) by
      simp only [bitcastE, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base, Proofs.ssF, accumulate_padding]
      simp only [show ∀ f : N → memory_byte, Vellvm.Utils.ListUtil.N.rev_loop_acc f 4 0 [] = [f 3, f 2, f 1, f 0] from fun f => rfl]
      simp only [memory_bytes_to_dvalue, Proofs.ss32, memory_bytes_to_dvalue_base]; rfl]
    erw [Proofs.llbc 32 _ _ fl .poison o s (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))]
    exact .val _ _ (.poison _ (.int 32) rfl)

end Ops

/-! ## Examples and mutations (rule 6; checked by `decide`) -/

section Examples

/-- `fpext` of the `float` sNaN `0x7FA00000`: Vellvm moves the payload and does not quiet it
(`0x7FF4000000000000`), which is `convNaN` and one of LLVM2Lean's candidates. Mutation: the quieted
value `0x7FFC000000000000` (LLVM's `APFloat` NaN) is not Vellvm's. -/
example : toBits64 (float_to_double (ofBits32 0x7FA00000#32)) = 0x7FF4000000000000#64 := by decide
example : LLVM2Lean.IR.FP.convNaN .float .double (0x7FA00000#32 : BitVec FTy.float.width)
    = 0x7FF4000000000000#64 := rfl
example : (0x7FF4000000000000#64 : BitVec FTy.double.width) ∈
    (castNaN .preferred .float .double 0x7FA00000#32).cands := List.mem_of_elem_eq_true (by decide)
example : toBits64 (float_to_double (ofBits32 0x7FA00000#32)) ≠ 0x7FFC000000000000#64 := by decide

/-- `fptrunc` of the `double` NaN `0x7FF0000000000001` (a low payload that truncates to zero): Vellvm
sets the quiet bit (`0x7FC00000`), as `convNaN ||| quietMask` does. Mutation: the unquieted
truncation `0x7F800000` (an infinity) is not Vellvm's result. -/
example : toBits32 (double_to_float (ofBits64 0x7FF0000000000001#64)) = 0x7FC00000#32 := by decide
example : LLVM2Lean.IR.FP.convNaN .double .float (0x7FF0000000000001#64 : BitVec FTy.double.width)
    ||| LLVM2Lean.IR.FP.quietMask .float = 0x7FC00000#32 := rfl
example : toBits32 (double_to_float (ofBits64 0x7FF0000000000001#64)) ≠ 0x7F800000#32 := by decide

/-- `bitcast i64 0x7FF0000000000001 → double → i64` on Vellvm's side (`Proofs.i2f64`,
`Proofs.f2i64`): the signalling NaN's payload is kept, both ways. Mutation: a flipped payload bit. -/
example : toBits64 (Floats.Float.of_bits (Integers.repr 64 0x7FF0000000000001)) = 0x7FF0000000000001#64 := by
  decide
example : (Equiv.Bridge.Int.toBV 64 (Proofs.fb (ofBits64 0x7FF0000000000001#64)) : BitVec 64)
    = 0x7FF0000000000001#64 := by
  rw [Proofs.fb_toBV, Equiv.Bridge.Float.toBits64_ofBits64]
example : toBits64 (Floats.Float.of_bits (Integers.repr 64 0x7FF0000000000001)) ≠ 0x7FF0000000000003#64 := by
  decide

/-- The same round trip on LLVM2Lean's side, at every oracle (`Proofs.llbc`), and at 32 bits. -/
example {H : Type} [LHeap H] [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    runMG o (castVal .bitcast fl (.int 64) (.fp .double) (.int 64 (.val 0x7FF0000000000001#64))) s
      = .ok (.int 64 (.val 0x7FF0000000000001#64)) :=
  Proofs.llbc 64 _ _ fl _ o s (.inl ⟨rfl, rfl, rfl⟩)
example : toBits32 (Floats.Float32.of_bits (Integers.repr 32 0x7F800001)) = 0x7F800001#32 := by decide

/-- Corpus: `../../llvm2lean/corpus/stage1/upstream/bitcast_le.ll:10`,
`%bitcast_int2float2 = bitcast i32 5033160 to float`, through `bitcast_i2f32` at every oracle; and
`:13`, `bitcast float 2.0 to i32` (`0x40000000`) through `bitcast_f2i32`. -/
example {H : Type} [LHeap H] [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtF (bitcastE (dtI 32) (.DVALUE_Base (.DVALUE_I 32 (Integers.repr 32 5033160))) dtF)
      (runMG o (castVal .bitcast fl (.int 32) (.fp .float)
        (.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 5033160))))) s) :=
  bitcast_i2f32 _ fl _ _ (.int 32 _) o s
example : toBits32 (Floats.Float32.of_bits (Integers.repr 32 5033160)) = 5033160#32 := by decide
example {H : Type} [LHeap H] [Who] (fl : CastFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty (dtI 32) (bitcastE dtF (.DVALUE_Base (.DVALUE_Float (ofBits32 0x40000000#32))) (dtI 32))
      (runMG o (castVal .bitcast fl (.fp .float) (.int 32) (.int 32 (.val (toBits32 (ofBits32 0x40000000#32))))) s) :=
  bitcast_f2i32 _ fl _ _ (.float _) o s
example : toBits32 (ofBits32 0x40000000#32) = 0x40000000#32 := Equiv.Bridge.Float.toBits32_ofBits32 _

/-- Corpus: `stage0/fidelity/fnan.ll`, `bitcast double %x to i64` of a NaN: `bitcast_f2i64` keeps the
payload, e.g. of the negative quiet NaN `0xFFF8000000000000` (x86's `0.0/0.0`). Mutation: not the
positive one. -/
example : (Equiv.Bridge.Int.toBV 64 (Proofs.fb (ofBits64 0xFFF8000000000000#64)) : BitVec 64)
    = 0xFFF8000000000000#64 := by
  rw [Proofs.fb_toBV, Equiv.Bridge.Float.toBits64_ofBits64]
example : (Equiv.Bridge.Int.toBV 64 (Proofs.fb (ofBits64 0xFFF8000000000000#64)) : BitVec 64)
    ≠ 0x7FF8000000000000#64 := by
  rw [Proofs.fb_toBV, Equiv.Bridge.Float.toBits64_ofBits64]
  exact (by decide : (0xFFF8000000000000#64 : BitVec 64) ≠ 0x7FF8000000000000#64)

/-- `fpext_nan`/`fptrunc_nan` instantiated at the sNaN `0x7FA00000` and the NaN `0x7FF0000000000001`
(any `fl` without `nnan`, e.g. `nsz ninf`). -/
example {H : Type} [LHeap H] (fp : FpCfg) (s : StG H) :=
  fpext_nan (H := H) fp [] { nsz := true, ninf := true } rfl (ofBits32 0x7FA00000#32) (by decide) s
example {H : Type} [LHeap H] (fp : FpCfg) (s : StG H) :=
  fptrunc_nan (H := H) fp [] { nsz := true, ninf := true } rfl (ofBits64 0x7FF0000000000001#64) (by decide) s

end Examples

end Equiv.Ops.FCast
