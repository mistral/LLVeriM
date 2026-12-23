import Equiv.Differences.D0011
import Equiv.Ops.MG
import Vellvm.Semantics.Operations.Conversion

/-!
# D-0011, conversions: the NaN of `fpext` (`float` → `double`) and `fptrunc` (`double` → `float`)

D-0011 (`DIFFERENCES.md`, both-allowed) covers NaN payload propagation. `D0011.lean` proves it
for `fadd`/`fsub`/`fmul`/`fdiv` on `double`; this file proves it for the two FP conversions on a NaN
operand, at the operation level, in the same form (E2 at `Orc.zero`, per-oracle, E3).

**Vellvm** (`Vellvm/Semantics/Operations/Conversion.lean:191-209`: `float_to_double` /
`double_to_float`, i.e. `Floats.Float.of_single` / `to_single`, `Vellvm/Numeric/Floats.lean:320-322`)
converts a NaN with `of_single_nan` / `to_single_nan` (`Floats.lean:209-226`):
* `fpext` keeps the sign and shifts the payload left by 29 (`expand_nan_payload`; signalling NaNs
  stay signalling since `Archi.float_of_single_preserves_sNaN = true`): `vExt_nan`, whose bits are
  LLVM2Lean's `FP.convNaN .float .double x` exactly.
* `fptrunc` quiets the payload (`quiet_nan_64_payload`), shifts it right by 29
  (`reduce_nan_payload`) and quiets it again (`quiet_nan_32`): `vTrunc_nan`, whose bits are
  `FP.convNaN .double .float x ||| FP.quietMask .float`.

**LLVM2Lean** (`LLVM2Lean/IR/Value/Float/Basic.lean:293-307` `convNaN`/`fpcast`,
`LLVM2Lean/IR/Sem/Float.lean:123-125` `fpcastCands`, `:259-268` `fcastVal`): the candidates of a NaN
result are `FP.nanRes` over `[convNaN x]`; det (`NanDefault.preferred`, `Orc.zero`) takes the
preferred NaN.

**Proved** (no `sorry`, no axiom beyond Lean's three), for every NaN operand `x`:
* E3: `ext_e3`, `trunc_e3`: some oracle makes LLVM2Lean's result Vellvm's (`ResultRel.Strict`);
  the key facts are `ext_mem`, `trunc_mem` (Vellvm's bits are among `fpcastCands`).
* per oracle: `ext_oracle_iff`, `trunc_oracle_iff`: related iff the candidate `pick` takes at `o` is
  Vellvm's NaN.
* E2 at `Orc.zero`: `ext_det_iff` (related iff `x = 0x7FC00000`, the positive preferred `float`
  NaN) and `trunc_det_iff` (related iff `x` is positive and its payload's top 23 bits are `0` or
  the quiet bit alone, the cases where Vellvm also gives `0x7FC00000`).

So no NaN operand of either conversion has a Vellvm result that LLVM2Lean cannot reach: the class
both-allowed holds for them. The examples give a disagreeing det case for each and a mutation.
-/

namespace Equiv.Differences.D0011Conv

open Vellvm.Numeric LLVM2Lean.IR
open Equiv.Bridge.Float (toBits32 toBits64 ofBits32 ofBits64)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Operations.Conversion (convert_pure convert_pure_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.EOU (EOU)

attribute [local instance] IPZ IPZTheory
local instance : Vellvm.Semantics.Interfaces.Params.Params :=
  @Vellvm.Semantics.Implementations.ParamsV.ParamsV IPZ IPZTheory

abbrev dtF : dtyp := .DTYPE_Base (.DTYPE_FP .FP_float)
abbrev dtD : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)

def vExt (x : BitVec 32) : EOU dvalue :=
  convert_pure (.Fpext []) dtF (.DVALUE_Base (.DVALUE_Float (ofBits32 x))) dtD
def vTrunc (x : BitVec 64) : EOU dvalue :=
  convert_pure (.Fptrunc []) dtD (.DVALUE_Base (.DVALUE_Double (ofBits64 x))) dtF

theorem sgn_toNat (b : Bool) : (if b = true then Float.Model.UnpackedFloat.Sign.negative
                else Float.Model.UnpackedFloat.Sign.positive).toBitVec.toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem convNaN_ext_toNat (x : BitVec 32) : (FP.convNaN .float .double x).toNat =
    (if x.msb then 2^63 else 0) + 2047*2^52 + (x.toNat % 2^23) * 2^29 := by
  have hf := Equiv.Bridge.Float.F32.fracField_toNat x
  simp only [FP.convNaN]
  simp only [BitVec.toNat_cast, Equiv.Ops.FloatRound.Proofs.packComponents_toNat, sgn_toNat]
  have e1 : FTy.double.fmt.exponentBits = 11 := rfl
  have e2 : FTy.double.fmt.mantissaBitsWithoutImplicit = 52 := rfl
  have e3 : FTy.float.fracBits = 23 := rfl
  have e4 : FTy.double.fracBits = 52 := rfl
  simp only [e1, e2, e3, e4, show (23:Nat) ≤ 52 from by decide, ite_true, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, hf, Nat.shiftLeft_eq]
  have : x.toNat % 2^23 < 2^23 := Nat.mod_lt _ (by decide)
  have h3 : x.toNat % 2 ^ 23 % 2 ^ 52 = x.toNat % 2^23 := Nat.mod_eq_of_lt (by omega)
  rw [h3, Nat.mod_eq_of_lt (by omega)]
  have e5 : (-1 : BitVec FTy.double.fmt.exponentBits).toNat = 2047 := rfl
  erw [e5]
  clear e1 e2 e3 e4 e5 hf
  have hmsb : @BitVec.msb FTy.float.width x = x.msb := rfl
  simp only [hmsb]
  cases hm : x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem convNaN_trunc_toNat (x : BitVec 64) : (FP.convNaN .double .float x).toNat =
    (if x.msb then 2^31 else 0) + 255*2^23 + (x.toNat % 2^52) / 2^29 := by
  have hf := Equiv.Bridge.Float.F64.fracField_toNat x
  simp only [FP.convNaN]
  simp only [BitVec.toNat_cast, Equiv.Ops.FloatRound.Proofs.packComponents_toNat, sgn_toNat]
  have e1 : FTy.float.fmt.exponentBits = 8 := rfl
  have e2 : FTy.float.fmt.mantissaBitsWithoutImplicit = 23 := rfl
  have e3 : FTy.float.fracBits = 23 := rfl
  have e4 : FTy.double.fracBits = 52 := rfl
  simp only [e1, e2, e3, e4, show ¬ (52:Nat) ≤ 23 from by decide, ite_false, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, hf, Nat.shiftRight_eq_div_pow]
  have : x.toNat % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]
  have e5 : (-1 : BitVec FTy.float.fmt.exponentBits).toNat = 255 := rfl
  erw [e5]
  clear e1 e2 e3 e4 e5 hf
  have hmsb : @BitVec.msb FTy.double.width x = x.msb := rfl
  simp only [hmsb]
  cases hm : x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
theorem shiftl_nat_toNat (p : positive) (n : Nat) : (Pos.shiftl_nat p n).toNat = p.toNat * 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftl_nat]
  | succ n ih => simp only [Pos.shiftl_nat, Pos.toNat_xO, ih, Nat.pow_succ]; ac_rfl

theorem shiftr_nat_toNat (p : positive) (n : Nat) (h : 2 ^ n ≤ p.toNat) :
    (Pos.shiftr_nat p n).toNat = p.toNat / 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftr_nat]
  | succ n ih =>
    have h' : 2 ^ n ≤ p.toNat := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) h
    have e := ih h'
    simp only [Pos.shiftr_nat]
    have hne : Pos.shiftr_nat p n ≠ xH := by
      intro c; rw [c] at e; simp at e
      have : 2 ≤ p.toNat / 2 ^ n := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]; rw [Nat.pow_succ] at h; omega
      omega
    rw [Equiv.Bridge.Num.pos_div2_toNat _ hne, e, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem iter_xO_toNat (n : Nat) (p : positive) : (Zaux.iter_nat xO n p).toNat = p.toNat * 2 ^ n := by
  induction n generalizing p with
  | zero => simp [Zaux.iter_nat]
  | succ n ih => simp only [Zaux.iter_nat, ih, Pos.toNat_xO, Nat.pow_succ]; ac_rfl

theorem to_pos_toNat (z : Z) (n : Nat) (h : z.toInt = n) (hn : 0 < n) : (Z.to_pos z).toNat = n := by
  cases z with
  | Z0 => simp at h; omega
  | Zpos p => simp [Z.to_pos] at h ⊢; exact_mod_cast h
  | Zneg p => simp at h; have := Pos.toNat_pos p; omega

theorem quiet64_toNat (p : positive) :
    (Floats.quiet_nan_64_payload p).toNat = (p.toNat ||| 2 ^ 51) % 2 ^ 52 := by
  unfold Floats.quiet_nan_64_payload
  apply to_pos_toNat
  · rw [Equiv.Bridge.Int.P_mod_two_p_toInt, Equiv.Bridge.Num.pos_lor_toNat, iter_xO_toNat]; simp
  · rw [Nat.or_mod_two_pow, show (2:Nat)^51 % 2^52 = 2^51 from rfl]
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos 51) Nat.right_le_or

theorem quiet32_toNat (p : positive) :
    (Floats.quiet_nan_32_payload p).toNat = (p.toNat ||| 2 ^ 22) % 2 ^ 23 := by
  unfold Floats.quiet_nan_32_payload
  apply to_pos_toNat
  · rw [Equiv.Bridge.Int.P_mod_two_p_toInt, Equiv.Bridge.Num.pos_lor_toNat, iter_xO_toNat]; simp
  · rw [Nat.or_mod_two_pow, show (2:Nat)^22 % 2^23 = 2^22 from rfl]
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos 22) Nat.right_le_or
theorem fpcast_nan (nd : NanDefault) (s d : FTy) (x : BitVec s.width) (hn : FP.isNaN s x = true) :
    FP.fpcast nd s d x = FP.nanRes nd d [FP.convNaN s d x] (FP.convNaN s d x ||| FP.quietMask d) := by
  have hu : FVM.IEEEFloat.unpack s.fmt (FP.core s x) = .notANumber := FVM.IEEEFloat.unpack_of_isNaN hn
  simp only [FP.fpcast, FVM.IEEEFloat.convert, hu, FVM.IEEEFloat.convertU, FP.ofCore]

theorem fpcastCands_nan (nd : NanDefault) (s d : FTy) (x : BitVec s.width) (hn : FP.isNaN s x = true) :
    fpcastCands nd {} s d x =
      (FP.nanRes nd d [FP.convNaN s d x] (FP.convNaN s d x ||| FP.quietMask d)).cands.eraseDups := by
  simp only [fpcastCands, flagCands, nszOpd]
  simp [fpcast_nan nd s d x hn]

-- det: the default is the preferred NaN
theorem fpcastCands_nan_pref (s d : FTy) (x : BitVec s.width) (hn : FP.isNaN s x = true) :
    decCand (fpcastCands .preferred {} s d x) 0 = .val (FP.preferredNaN d) := by
  rw [fpcastCands_nan _ s d x hn]
  simp only [FP.nanRes, FP.Res.cands]
  exact Equiv.Differences.D0011.decCand_eraseDups_head _ _

theorem mem_fpcastCands (nd : NanDefault) (s d : FTy) (x : BitVec s.width) (hn : FP.isNaN s x = true)
    {c : BitVec d.width} (hc : c ∈ FP.nanCands d [FP.convNaN s d x]) : c ∈ fpcastCands nd {} s d x := by
  rw [fpcastCands_nan _ s d x hn, List.mem_eraseDups]
  exact Equiv.Ops.FloatRound.Proofs.mem_nanRes hc
theorem or_two_pow (a k : Nat) :
    a ||| 2 ^ k = if a % 2 ^ (k+1) < 2 ^ k then a + 2 ^ k else a := by
  have hd : a = 2 ^ (k+1) * (a / 2 ^ (k+1)) + a % 2 ^ (k+1) := (Nat.div_add_mod a _).symm
  have hl : a % 2 ^ (k+1) < 2 ^ (k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize a / 2 ^ (k+1) = H at hd
  generalize a % 2 ^ (k+1) = r at hd hl
  subst hd
  have hp : 2 ^ (k+1) = 2 * 2 ^ k := Nat.pow_succ'
  have hr : r ||| 2 ^ k < 2 ^ (k+1) :=
    Nat.or_lt_two_pow hl (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  have key : (2 ^ (k+1) * H + r) ||| 2 ^ k = 2 ^ (k+1) * H + (r ||| 2 ^ k) := by
    rw [Nat.two_pow_add_eq_or_of_lt hl, Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt hr]
  rw [key]
  by_cases h : r < 2 ^ k
  · rw [Nat.or_two_pow_eq_add_of_lt h]; simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have hl' : r - 2 ^ k < 2 ^ k := by omega
    have e : r = 2 ^ k * 1 + (r - 2 ^ k) := by omega
    have : r ||| 2 ^ k = r := by
      rw [e, Nat.two_pow_add_eq_or_of_lt hl', Nat.mul_one, Nat.or_comm (2^k), Nat.or_assoc, Nat.or_self]
    rw [this]

theorem vExt_nan (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    ∃ f, vExt x = .raise_ret (.DVALUE_Base (.DVALUE_Double f)) ∧ Binary.is_nan 53 1024 f = true ∧
      toBits64 f = FP.convNaN .float .double x := by
  have hx : toBits32 (ofBits32 x) = x := Equiv.Bridge.Float.toBits32_ofBits32 x
  have hv : vExt x = .raise_ret (.DVALUE_Base (.DVALUE_Double
      (Vellvm.Semantics.Operations.Conversion.float_to_double (ofBits32 x)))) := rfl
  rw [hv]
  generalize ofBits32 x = g at hx
  have hg : Binary.is_nan 24 128 g = true := by
    rw [← Equiv.Bridge.Float.isNaN_toBits32, hx]; exact hn
  cases g with
  | B754_nan s p H =>
    refine ⟨Binary.B754_nan s (Floats.Float.expand_nan_payload p) (Floats.Float.expand_nan_proof p H), rfl, rfl, ?_⟩
    have hp := (Equiv.Bridge.Float.nan_pl_24_iff p).1 H
    have hxn := congrArg BitVec.toNat hx
    have hms := Equiv.Bridge.Float.msb_toBits32 (.B754_nan s p H)
    rw [hx] at hms
    rw [Equiv.Bridge.Float.toBits32_nan, BitVec.toNat_ofNat] at hxn
    apply BitVec.eq_of_toNat_eq
    rw [Equiv.Bridge.Float.toBits64_nan, BitVec.toNat_ofNat]
    erw [convNaN_ext_toNat x]
    rw [Floats.Float.expand_nan_payload, shiftl_nat_toNat, hms]
    simp only [Binary.Bsign]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxn ⊢ <;> omega
  | _ => simp [Binary.is_nan] at hg

theorem vTrunc_nan (x : BitVec 64) (hn : FP.isNaN .double x = true) :
    ∃ f, vTrunc x = .raise_ret (.DVALUE_Base (.DVALUE_Float f)) ∧ Binary.is_nan 24 128 f = true ∧
      toBits32 f = FP.convNaN .double .float x ||| FP.quietMask .float := by
  have hx : toBits64 (ofBits64 x) = x := Equiv.Bridge.Float.toBits64_ofBits64 x
  have hv : vTrunc x = .raise_ret (.DVALUE_Base (.DVALUE_Float
      (Vellvm.Semantics.Operations.Conversion.double_to_float (ofBits64 x)))) := rfl
  rw [hv]
  generalize ofBits64 x = g at hx
  have hg : Binary.is_nan 53 1024 g = true := by
    rw [← Equiv.Bridge.Float.isNaN_toBits64, hx]; exact hn
  cases g with
  | B754_nan s p H =>
    refine ⟨Binary.B754_nan s (Floats.quiet_nan_32_payload (Floats.Float.reduce_nan_payload p))
      (Floats.quiet_nan_32_proof _), rfl, rfl, ?_⟩
    have hp := (Equiv.Bridge.Float.nan_pl_53_iff p).1 H
    have hxn := congrArg BitVec.toNat hx
    have hms := Equiv.Bridge.Float.msb_toBits64 (.B754_nan s p H)
    rw [hx] at hms
    rw [Equiv.Bridge.Float.toBits64_nan, BitVec.toNat_ofNat] at hxn
    apply BitVec.eq_of_toNat_eq
    have hor : (FP.convNaN .double .float x ||| FP.quietMask .float).toNat =
        (FP.convNaN .double .float x).toNat ||| (FP.quietMask .float).toNat := BitVec.toNat_or _ _
    rw [Equiv.Bridge.Float.toBits32_nan, BitVec.toNat_ofNat]
    erw [hor, convNaN_trunc_toNat x]
    rw [hms]
    have hq : (FP.quietMask .float).toNat = 2 ^ 22 := by decide
    rw [hq, quiet32_toNat, Floats.Float.reduce_nan_payload]
    have hq64 : (Floats.quiet_nan_64_payload p).toNat = p.toNat ||| 2 ^ 51 := by
      rw [quiet64_toNat, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hp (by decide))]
    rw [shiftr_nat_toNat _ _ (by rw [hq64]; exact Nat.le_trans (by decide) Nat.right_le_or), hq64]
    have hxp : x.toNat % 2 ^ 52 = p.toNat := by
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxn <;> omega
    rw [hxp, Nat.or_div_two_pow, show (2:Nat) ^ 51 / 2 ^ 29 = 2 ^ 22 from rfl, Nat.or_assoc, Nat.or_self]
    have hqlt : p.toNat / 2 ^ 29 < 2 ^ 23 := by omega
    generalize p.toNat / 2 ^ 29 = q at hqlt ⊢
    rw [or_two_pow q 22, or_two_pow _ 22]
    simp only [Binary.Bsign]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> split <;> omega
  | _ => simp [Binary.is_nan] at hg

open Equiv.Bridge Equiv.Ops
open LLVM2Lean.IR (Val Outcome PVal fcastVal fpcastCands)

section L
variable {H : Type} [LLVM2Lean.IR.LHeap H]

def extL (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) (x : BitVec 32) : Except Outcome Val :=
  runMG o (fcastVal {} .fpext {} false (.fp .float) (.fp .double) (.int 32 (.val x))) s
def truncL (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) (x : BitVec 64) : Except Outcome Val :=
  runMG o (fcastVal {} .fptrunc {} false (.fp .double) (.fp .float) (.int 64 (.val x))) s

theorem extL_run (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) (x : BitVec 32) :
    extL o s x = .ok (.int 64 (decCand (fpcastCands .preferred {} .float .double x)
      (pickIdx {} (fpcastCands .preferred {} .float .double x) o s))) := by
  exact (fcastVal_fp_run {} .fpext (.inr rfl) {} false .float .double rfl rfl (.val x) o s).trans
    (runMG_map_pick _ _ _ _ _)

theorem truncL_run (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) (x : BitVec 64) :
    truncL o s x = .ok (.int 32 (decCand (fpcastCands .preferred {} .double .float x)
      (pickIdx {} (fpcastCands .preferred {} .double .float x) o s))) := by
  exact (fcastVal_fp_run {} .fptrunc (.inl rfl) {} false .double .float rfl rfl (.val x) o s).trans
    (runMG_map_pick _ _ _ _ _)

theorem pickIdx_zero {w : Nat} (cs : List (BitVec w)) (s : LLVM2Lean.IR.StG H) :
    pickIdx {} cs FVM.Orc.zero s = 0 := by
  unfold pickIdx; split <;> rfl
end L

section R
open LLVM2Lean.IR (Val.int.injEq)
theorem strict_float_pval (f : Bits.binary32) (r : PVal 32) :
    ResultRel.Strict PtrMap.empty dtF (.raise_ret (.DVALUE_Base (.DVALUE_Float f))) (.ok (.int 32 r)) ↔
      r = .val (toBits32 f) := by
  rw [← resultRelStrict?_iff]
  cases r with
  | val b =>
    simp only [resultRelStrict?, valRel?, baseRel?]
    simp only [beq_iff_eq, Val.int.injEq, true_and]
    constructor
    · intro h; cases (eq_of_heq h); rfl
    · intro h; cases h; rfl
  | poison => simp [resultRelStrict?, valRel?, baseRel?]

theorem strict_double_pval (f : Bits.binary64) (r : PVal 64) :
    ResultRel.Strict PtrMap.empty dtD (.raise_ret (.DVALUE_Base (.DVALUE_Double f))) (.ok (.int 64 r)) ↔
      r = .val (toBits64 f) :=
  Equiv.Differences.D0011.strict_double_pval _ f r
end R

section N
open LLVM2Lean.IR
theorem isNaN_convNaN_ext (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    FP.isNaN .double (FP.convNaN .float .double x) = true := by
  rw [Equiv.Bridge.Float.F32.isNaN_eq] at hn
  erw [Equiv.Bridge.Float.F64.isNaN_eq]; erw [convNaN_ext_toNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
  have : x.toNat % 2^23 < 2^23 := Nat.mod_lt _ (by decide)
  split <;> omega

theorem ext_mem (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    FP.convNaN .float .double x ∈ fpcastCands .preferred {} .float .double x :=
  mem_fpcastCands _ .float .double x hn
    (Equiv.Ops.FloatRound.Proofs.mem_nanCands_ins List.mem_cons_self (isNaN_convNaN_ext x hn))

theorem nanCands_float_nonNaN (y : BitVec FTy.float.width) (hy : FP.isNaN .float y = false) :
    FP.nanCands .float [y] = FP.nanCands .float [] := by
  have : List.filter (FP.isNaN FTy.float) [y] = [] := by simp [hy]
  unfold FP.nanCands; rw [this]; rfl

theorem quietMask32_toNat : (FP.quietMask .float).toNat = 2 ^ 22 := by decide

theorem or_quiet32_toNat (y : BitVec FTy.float.width) :
    (y ||| FP.quietMask .float).toNat = y.toNat ||| 2 ^ 22 := by
  rw [BitVec.toNat_or]; exact congrArg _ quietMask32_toNat

theorem nat_quiet_nan (n : Nat) (h1 : n / 2 ^ 23 % 2 ^ 8 = 255) (_h2 : n % 2 ^ 23 ≠ 0) :
    (n ||| 2 ^ 22) / 2 ^ 23 % 2 ^ 8 = 255 ∧ (n ||| 2 ^ 22) % 2 ^ 23 ≠ 0 := by
  rw [or_two_pow]; split <;> omega

theorem nat_quiet_nonNaN (n : Nat) (h : n < 2 ^ 32) (h1 : n / 2 ^ 23 % 2 ^ 8 = 255)
    (h2 : n % 2 ^ 23 = 0) :
    (n ||| 2 ^ 22) = 2143289344 ∨ (n ||| 2 ^ 22) = 4290772992 := by
  rw [or_two_pow]; split <;> omega

theorem isNaN32_or_quiet (y : BitVec FTy.float.width) (hy : FP.isNaN .float y = true) :
    FP.isNaN .float (y ||| FP.quietMask .float) = true := by
  erw [Equiv.Bridge.Float.F32.isNaN_eq] at hy; erw [Equiv.Bridge.Float.F32.isNaN_eq]
  erw [or_quiet32_toNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
  exact nat_quiet_nan _ hy.1 hy.2

theorem or_quiet32_nonNaN (y : BitVec FTy.float.width) (he : y.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hy : FP.isNaN .float y = false) :
    y ||| FP.quietMask .float = 0x7FC00000#32 ∨ y ||| FP.quietMask .float = 0xFFC00000#32 := by
  erw [Equiv.Bridge.Float.F32.isNaN_eq] at hy
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at hy
  have h2 : y.toNat % 2 ^ 23 = 0 := hy.resolve_left (fun h => h he)
  rcases nat_quiet_nonNaN y.toNat y.isLt he h2 with h | h
  · left; apply BitVec.eq_of_toNat_eq; rw [or_quiet32_toNat]; exact h
  · right; apply BitVec.eq_of_toNat_eq; rw [or_quiet32_toNat]; exact h

theorem convNaN_trunc_exp (x : BitVec 64) :
    (FP.convNaN .double .float x).toNat / 2 ^ 23 % 2 ^ 8 = 255 := by
  have e := convNaN_trunc_toNat x
  have : x.toNat % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
  erw [e]; split <;> omega

theorem trunc_mem (x : BitVec 64) (hn : FP.isNaN .double x = true) :
    FP.convNaN .double .float x ||| FP.quietMask .float ∈ fpcastCands .preferred {} .double .float x := by
  apply mem_fpcastCands _ .double .float x hn
  have hexp := convNaN_trunc_exp x
  generalize hyd : FP.convNaN .double .float x = y at hexp ⊢
  by_cases hy : FP.isNaN .float y = true
  · exact Equiv.Ops.FloatRound.Proofs.mem_nanCands_of (isNaN32_or_quiet y hy)
      (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.mem_cons_self, hy⟩,
        List.mem_cons_self⟩))
  · have hy' : FP.isNaN .float y = false := by simpa using hy
    rw [nanCands_float_nonNaN _ hy']
    have m1 : (0x7FC00000#32 : BitVec FTy.float.width) ∈ FP.nanCands FTy.float [] :=
      List.mem_of_elem_eq_true (by decide)
    have m2 : (0xFFC00000#32 : BitVec FTy.float.width) ∈ FP.nanCands FTy.float [] :=
      List.mem_of_elem_eq_true (by decide)
    rcases or_quiet32_nonNaN y hexp hy' with hc | hc <;> rw [hc]
    · exact m1
    · exact m2
end N

section Main
variable {H : Type} [LLVM2Lean.IR.LHeap H]
open LLVM2Lean.IR

/-- E3, fpext. -/
theorem ext_e3 (s : StG H) (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    ∃ o, ResultRel.Strict PtrMap.empty dtD (vExt x) (extL o s x) := by
  obtain ⟨f, hv, -, hb⟩ := vExt_nan x hn
  obtain ⟨o, ho⟩ := fcastVal_fp_reach (H := H) {} .fpext (.inr rfl) {} false .float .double rfl rfl
    (.val x) s (p := .val (FP.convNaN .float .double x)) (.inr ⟨_, ext_mem x hn, rfl⟩)
  refine ⟨o, ?_⟩
  rw [hv, extL]; erw [ho]; exact (strict_double_pval f (.val _)).2 (congrArg PVal.val hb.symm)

/-- E3, fptrunc. -/
theorem trunc_e3 (s : StG H) (x : BitVec 64) (hn : FP.isNaN .double x = true) :
    ∃ o, ResultRel.Strict PtrMap.empty dtF (vTrunc x) (truncL o s x) := by
  obtain ⟨f, hv, -, hb⟩ := vTrunc_nan x hn
  obtain ⟨o, ho⟩ := fcastVal_fp_reach (H := H) {} .fptrunc (.inl rfl) {} false .double .float rfl rfl
    (.val x) s (p := .val (FP.convNaN .double .float x ||| FP.quietMask .float))
    (.inr ⟨_, trunc_mem x hn, rfl⟩)
  refine ⟨o, ?_⟩
  rw [hv, truncL]; erw [ho]; exact (strict_float_pval f (.val _)).2 (congrArg PVal.val hb.symm)

/-- Per oracle, fpext. -/
theorem ext_oracle_iff (o : FVM.Orc) (s : StG H) (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    ResultRel.Strict PtrMap.empty dtD (vExt x) (extL o s x) ↔
      decCand (fpcastCands .preferred {} .float .double x)
        (pickIdx {} (fpcastCands .preferred {} .float .double x) o s) =
        .val (FP.convNaN .float .double x) := by
  obtain ⟨f, hv, -, hb⟩ := vExt_nan x hn
  rw [hv, extL_run, strict_double_pval, hb]; exact Iff.rfl

theorem trunc_oracle_iff (o : FVM.Orc) (s : StG H) (x : BitVec 64) (hn : FP.isNaN .double x = true) :
    ResultRel.Strict PtrMap.empty dtF (vTrunc x) (truncL o s x) ↔
      decCand (fpcastCands .preferred {} .double .float x)
        (pickIdx {} (fpcastCands .preferred {} .double .float x) o s) =
        .val (FP.convNaN .double .float x ||| FP.quietMask .float) := by
  obtain ⟨f, hv, -, hb⟩ := vTrunc_nan x hn
  rw [hv, truncL_run, strict_float_pval, hb]; exact Iff.rfl

theorem pval_val_iff {w : Nat} (a b : BitVec w) : (PVal.val a = .val b) ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-- E2 at det, fpext: they agree iff the operand is the positive preferred NaN `0x7FC00000`. -/
theorem ext_det_iff (s : StG H) (x : BitVec 32) (hn : FP.isNaN .float x = true) :
    ResultRel.Strict PtrMap.empty dtD (vExt x) (extL FVM.Orc.zero s x) ↔ x = 0x7FC00000#32 := by
  rw [ext_oracle_iff _ s x hn, pickIdx_zero, fpcastCands_nan_pref .float .double x hn, pval_val_iff]
  have hc := convNaN_ext_toNat x
  have hm : x.msb = decide (2 ^ 31 ≤ x.toNat) := by
    rw [BitVec.msb_eq_decide]
  erw [Equiv.Bridge.Float.F32.isNaN_eq] at hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hp : (FP.preferredNaN FTy.double).toNat = 0x7FF8000000000000 := by decide
  constructor
  · intro h
    have h' : (FP.preferredNaN FTy.double).toNat = (FP.convNaN .float .double x).toNat :=
      congrArg BitVec.toNat h
    rw [hp, hc] at h'
    apply BitVec.eq_of_toNat_eq
    show _ = 2143289344
    cases hb : x.msb <;> rw [hb] at hm h' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h'
    · have hm' : ¬ 2 ^ 31 ≤ x.toNat := of_decide_eq_false hm.symm
      omega
    · omega
  · intro h; subst h; rfl

theorem nat_trunc_pref (m : Bool) (q : Nat) (hq : q < 2 ^ 23) :
    ((if m = true then 2 ^ 31 else 0) + 255 * 2 ^ 23 + q) ||| 2 ^ 22 = 0x7FC00000 ↔
      m = false ∧ (q = 0 ∨ q = 2 ^ 22) := by
  rw [or_two_pow]
  cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true, true_and, reduceCtorEq, false_and,
    iff_false] <;> split <;> omega

/-- E2 at det, fptrunc: they agree iff the operand is positive and the top 23 bits of its payload
are zero or the quiet bit only (Vellvm then returns `0x7FC00000`). -/
theorem trunc_det_iff (s : StG H) (x : BitVec 64) (hn : FP.isNaN .double x = true) :
    ResultRel.Strict PtrMap.empty dtF (vTrunc x) (truncL FVM.Orc.zero s x) ↔
      x.msb = false ∧ (x.toNat % 2 ^ 52 / 2 ^ 29 = 0 ∨ x.toNat % 2 ^ 52 / 2 ^ 29 = 2 ^ 22) := by
  rw [trunc_oracle_iff _ s x hn, pickIdx_zero, fpcastCands_nan_pref .double .float x hn, pval_val_iff]
  have hq := or_quiet32_toNat (FP.convNaN .double .float x)
  rw [convNaN_trunc_toNat] at hq
  have hp : (FP.preferredNaN FTy.float).toNat = 0x7FC00000 := by decide
  have hlt : x.toNat % 2 ^ 52 / 2 ^ 29 < 2 ^ 23 := by
    have : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    omega
  rw [← nat_trunc_pref _ _ hlt, ← hq, ← hp]
  exact ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h.symm⟩
end Main

section Examples
open LLVM2Lean.IR
example : FP.convNaN .float .double (0x7FA00000#32 : BitVec FTy.float.width) = 0x7FF4000000000000#64 := rfl
example : FP.convNaN .double .float (0xFFF0000000000001#64 : BitVec FTy.double.width) ||| FP.quietMask .float =
    0xFFC00000#32 := rfl
example (s : St) : ¬ ResultRel.Strict PtrMap.empty dtD (vExt 0x7FA00000#32) (extL FVM.Orc.zero s 0x7FA00000#32) := by
  rw [ext_det_iff s _ (by decide)]; decide
example (s : St) : ∃ o, ResultRel.Strict PtrMap.empty dtD (vExt 0x7FA00000#32) (extL o s 0x7FA00000#32) :=
  ext_e3 s _ (by decide)
example (s : St) : ResultRel.Strict PtrMap.empty dtF (vTrunc 0x7FF0000000000001#64)
    (truncL FVM.Orc.zero s 0x7FF0000000000001#64) := by
  rw [trunc_det_iff s _ (by decide)]; decide
example (s : St) : ¬ ResultRel.Strict PtrMap.empty dtF (vTrunc 0xFFF0000000000001#64)
    (truncL FVM.Orc.zero s 0xFFF0000000000001#64) := by
  rw [trunc_det_iff s _ (by decide)]; decide
example (s : St) : ∃ o, ResultRel.Strict PtrMap.empty dtF (vTrunc 0xFFF0000000000001#64)
    (truncL o s 0xFFF0000000000001#64) := trunc_e3 s _ (by decide)
end Examples

/-- Mutation: fpext of 0x7FA00000 is not 0x7FF8000000000000 in Vellvm. -/
example : FP.convNaN .float .double (0x7FA00000#32 : BitVec FTy.float.width) ≠ 0x7FF8000000000000#64 := by
  intro h; cases h

end Equiv.Differences.D0011Conv
