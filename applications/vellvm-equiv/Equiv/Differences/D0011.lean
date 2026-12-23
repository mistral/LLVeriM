import Equiv.Ops.Result
import Equiv.Bridge.Float
import Equiv.Ops.FloatRound
import LLVM2Lean.IR.Sem.Float
import LLVM2Lean.IR.Spec.Float.Pick

/-!
# D-0011: the NaN of a `double` binary operation (DIFFERENCES.md)

Form: **characterisation of one operation**.

**Proved** (no `sorry`, no axiom beyond Lean's): the full characterisation `fop_agree_iff`
(`FopAgreeIff`, E2, at `Orc.zero`), its value form `fop_agree_iff_val` (`FopAgreeIffVal`, poison
included), and E3: `vellvm_mem_cands` (`VellvmMemCands`) and `e3_reach` (`E3Reach`). The non-NaN
operands use the rounding bridge (`Equiv/Ops/FloatRound.lean`: `bits64`, `nan64`). Also proved:
`nan_operand_agree_iff` (the NaN-operand case), `nan_oracle_agree_iff` (on a NaN operand at
**every** oracle: related iff the candidate `pick` takes is Vellvm's NaN), `nan_vellvm_mem_cands`,
`nan_e3_reach`, and the reductions `fop_agree_iff_val_of` and `e3_reach_of_vellvm_mem_cands`.

## The two operations

* **Vellvm**: `eval_fop op (DTYPE_FP FP_double)` (`Vellvm/Semantics/DynamicValues.lean:975`),
  through `double_op` (`:940-946`; Rocq `src/rocq/Semantics/DynamicValues.v:1074`) =
  `b64_plus` / `b64_minus` / `b64_mult` / `b64_div` at `FT_Rounding = mode_NE` (`:116`). These are
  Flocq's `Bplus` … with `binop_nan_pl64` (`Flocq/IEEE754/Bits.lean:253-259`): a NaN result is the
  **first NaN operand, unchanged** (sign, quiet bit and payload); with no NaN operand it is
  `default_nan_pl64`, the positive quiet NaN `0x7FF8000000000000`.
* **LLVM2Lean**: `fbinVal {} op {} .double` (`LLVM2Lean/IR/Sem/Float.lean:227-234`), the step of
  `fadd` … `fdiv` without flags or contractions (`fbinCVal _ _ _ _ []`, `:405-408`), run at
  `Orc.zero` (det). It computes the candidates `fbinCands .preferred op {} .double x y` (`:112`; NaN
  set `nanRes`, `LLVM2Lean/IR/Value/Float/Basic.lean:198-223`, citing
  `LangRef c46feed:4373-4388`), default first, and `pick` (`Sem/Float.lean:92-94`) takes candidate
  `Orc.zero`'s answer, 0: the default. Under `FpCfg`'s default `nan := .preferred`
  (`Value/Float/Cfg.lean:48`), a NaN result defaults to the preferred NaN `0x7FF8000000000000`.

Both are IEEE 754 round-to-nearest-even otherwise. So they disagree exactly when the result is a
NaN that Vellvm takes from an operand and that operand is not `0x7FF8000000000000`:

`cond x y := if isNaN x then x ≠ 0x7FF8000000000000 else (isNaN y ∧
y ≠ 0x7FF8000000000000)`.

When an operand is a NaN the result is a NaN on both sides (IEEE 754-2019 §6.2.3), and Vellvm's
first NaN operand is `x` if `x` is a NaN, else `y`. When no operand is a NaN, Vellvm's NaN (`0 · ∞`,
`∞ − ∞`, `0 / 0`, `∞ / ∞`) is `default_nan_pl64`, the preferred NaN, which LLVM2Lean's default
also is.

**Tested** (scratch evaluation, `#eval` with the compiled code; not a proof). The checker
`resultRelStrict?` against `!cond` agrees on 32 768 cases out of 32 768: 4 operations × (64 × 64
operand pairs: 16 specials, namely ±0, ±∞, ±qNaN, sNaNs, subnormals, the largest finite, ±1 and
3.14, plus 48 pseudo-random bit patterns), and 4 × (64 × 64 pairs in [1, 2), rounding-heavy).

## Class and E3

`both-allowed` (DIFFERENCES.md D-0011): LangRef c46feed:4373-4393 allows both NaNs. **E3**:
Vellvm's result is always one of LLVM2Lean's candidates (`VellvmMemCands`, proved:
`vellvm_mem_cands`), so some oracle reaches it (`E3Reach`, proved: `e3_reach`, through
`decCand_surj`, `Sem/Float.lean:78-82`).

## Scope

* LLVM2Lean's configuration is the default `FpCfg.nan := .preferred`. Under
  `--nan-default propagate` (`apfNaN`: the first NaN operand, quieted), the condition would be
  different (the first NaN operand is signalling); it is not stated here.
* Vectors `<N x double>` (Vellvm's `eval_fop` per lane) are not stated here.

* `frem`: Vellvm raises `raise_error "unimplemented double operation"` (`DynamicValues.lean:950`),
  so there is no claim to compare. It is excluded (`FOp`).
* Value flags (`nnan`, `ninf`, `nsz`, …) and contractions are not covered: the operation is taken
  without flags. Vellvm's `eval_fop` takes no flags.
* `float` (binary32): the same cause shows through `binop_nan_pl32`. It is not stated here.

## Proofs

* `nan_operand_agree_iff`: an operand is a NaN. Both results are NaNs, and the characterisation
  follows from `binop_nan_pl64`, `Bplus`'s NaN case (`Flocq/IEEE754/BinarySingleNaN.lean:436`,
  `B2BSN` maps every NaN to the single NaN), `toBits64_nan` and `isNaN_toBits64`, and on
  LLVM2Lean's side `addU`'s first cases (`fvm/FVM/Libraries/IEEEFloat/Arith.lean:53-54`) with
  `nanRes`'s default. No rounding is involved.
* `fop_agree_iff`, the full form, also needs agreement on non-NaN operands: Flocq's
  `binary_normalize` at `mode_NE` against FVM's `addU` / `mulU` / `divU` + `round` at `.rne`. That
  is the rounding bridge `FloatRound.bits64` (`Equiv/Ops/FloatRound.lean`): LLVM2Lean's bits are
  Vellvm's when Vellvm's result is not a NaN; when it is a NaN with no NaN operand, Vellvm's is the
  default NaN (`nan64`, `binop_nan_pl64_none`), whose bits are the preferred NaN (`default64`),
  LLVM2Lean's candidate at index 0. The full forms are stated as `Prop`s and proved by the theorems
  `fop_agree_iff`, `fop_agree_iff_val`, `vellvm_mem_cands` and `e3_reach`.
-/

namespace Equiv.Differences.D0011

open Equiv.Bridge Equiv.Ops
open Equiv.Bridge.Float (toBits64 ofBits64)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (fbinop)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_fop)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome PVal FBinOp St fbinVal fbinCands)

attribute [local instance] IPZ IPZTheory

/-- The four operations both sides define on `double`. -/
inductive FOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- Vellvm's opcode. -/
def FOp.vop : FOp → fbinop
  | .add => .FAdd
  | .sub => .FSub
  | .mul => .FMul
  | .div => .FDiv

/-- LLVM2Lean's opcode. -/
def FOp.lop : FOp → FBinOp
  | .add => .fadd
  | .sub => .fsub
  | .mul => .fmul
  | .div => .fdiv

/-- Vellvm's `double`. -/
abbrev dtD : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)

/-- Vellvm's `double` value with these bits (`b64_of_bits`, a bijection). -/
def dbl (x : BitVec 64) : dvalue := .DVALUE_Base (.DVALUE_Double (ofBits64 x))

/-- **Vellvm's operation** on the `double`s with bits `x` and `y`. -/
def opV (op : FOp) (x y : BitVec 64) : EOU dvalue := eval_fop op.vop dtD (dbl x) (dbl y)

/-- A computation of LLVM2Lean's monad run at oracle `o` from state `s`: its result, or, for a run
with no result (none here: `fbinVal` always returns), a no-claim outcome. -/
def runM {α : Type} (o : FVM.Orc) (m : LLVM2Lean.IR.M α) (s : St) : Except Outcome α :=
  match m.run o s with
  | .ret _ (r, _) => r
  | .div _ => .error (.unsupported "no result")

/-- LLVM2Lean's step on two `double` values, at oracle `o`, from state `s`. -/
def stepL (o : FVM.Orc) (op : FOp) (s : St) (a b : Val) : Except Outcome Val :=
  haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  runM o (fbinVal {} op.lop {} .double a b) s

/-- **LLVM2Lean's operation**, det (`Orc.zero`), on the `double`s with bits `x` and `y`. -/
def opL (op : FOp) (s : St) (x y : BitVec 64) : Except Outcome Val :=
  stepL FVM.Orc.zero op s (.int 64 (.val x)) (.int 64 (.val y))

/-- LangRef's preferred NaN, `0x7FF8000000000000` (`LangRef c46feed:4378`). Both sides return it on
a NaN result with no NaN operand. -/
def preferred : BitVec 64 := 0x7FF8000000000000#64

/-- **Where they disagree**: Vellvm's NaN, the first NaN operand, is not the preferred NaN. -/
def cond (x y : BitVec 64) : Bool :=
  if LLVM2Lean.IR.FP.isNaN .double x then x != preferred
  else LLVM2Lean.IR.FP.isNaN .double y && y != preferred

/-! ## Lemmas for the NaN-operand case

Both entry operations, computed when an operand is a NaN: Vellvm returns the first NaN operand
(`opV_nan`), LLVM2Lean at `Orc.zero` the preferred NaN (`opL_eq`, `cands_nan`). -/

section Lemmas
open Vellvm.Semantics.DynamicValues (eval_fop_base double_op)
open LLVM2Lean.IR (Val.int.injEq)

theorem strict_double_iff (ι : PtrMap) (f : Bits.binary64) (b : BitVec 64) :
    ResultRel.Strict ι dtD (.raise_ret (.DVALUE_Base (.DVALUE_Double f))) (.ok (.int 64 (.val b))) ↔
      toBits64 f = b := by
  rw [← resultRelStrict?_iff]
  simp only [resultRelStrict?, valRel?, baseRel?, ← Float.toBits64_eq_ofInt]
  simp only [beq_iff_eq, Val.int.injEq, true_and]
  constructor
  · intro h; cases (eq_of_heq h); rfl
  · intro h; rw [h]

theorem isNaN_ofBits64 (x : BitVec 64) :
    Binary.is_nan 53 1024 (ofBits64 x) = LLVM2Lean.IR.FP.isNaN .double x := by
  rw [← Float.isNaN_toBits64, Float.toBits64_ofBits64]

section
open LLVM2Lean.IR
theorem pick_zero (cs : List (BitVec 64)) (s : St) :
    haveI : Who := Who.main
    runM FVM.Orc.zero (Val.int 64 <$> pick {} cs) s = .ok (.int 64 (decCand cs 0)) := by
  unfold runM pick
  by_cases h : ((({} : FpCfg).reads == FpReads.always) || decide (2 ≤ cs.length)) = true
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

theorem fbinVal_eq (op : FOp) (x y : BitVec 64) :
    haveI : Who := Who.main
    (fbinVal (H := Mem) {} op.lop {} .double (.int 64 (.val x)) (.int 64 (.val y))) =
      Val.int 64 <$> pick {} (fbinCands .preferred op.lop {} .double x y) := by
  simp [fbinVal, FTy.arith, Val.asInt_int, FTy.width]

theorem opL_eq (op : FOp) (s : St) (x y : BitVec 64) :
    opL op s x y = .ok (.int 64 (decCand (fbinCands .preferred op.lop {} .double x y) 0)) := by
  have h := fbinVal_eq op x y
  unfold opL stepL
  rw [h]
  exact pick_zero _ s


theorem preferredNaN_double : FP.preferredNaN .double = preferred := rfl

theorem unpack_nan {x : BitVec 64} (h : FP.isNaN .double x = true) :
    FVM.IEEEFloat.unpack FTy.double.fmt (FP.core .double x) = .notANumber :=
  FVM.IEEEFloat.unpack_of_isNaN h

theorem bits_nan (op : FOp) (x y : BitVec 64)
    (h : (FP.isNaN .double x || FP.isNaN .double y) = true) :
    op.lop.bits .preferred .double x y =
      .nan preferred ((FP.nanCands .double [x, y]).filter (· != preferred)) := by
  have hu : ∀ z : BitVec 64, FP.isNaN .double z = true →
      FVM.IEEEFloat.unpack FTy.double.fmt (FP.core .double z) = .notANumber := fun z hz => unpack_nan hz
  simp only [FOp.lop, FBinOp.bits]
  rcases Bool.or_eq_true_iff.mp h with hx | hy
  · cases op <;> simp [FVM.IEEEFloat.add, FVM.IEEEFloat.sub, FVM.IEEEFloat.mul, FVM.IEEEFloat.div,
      FVM.IEEEFloat.Out.ofOp, FOp.lop, hu x hx, FVM.IEEEFloat.addU, FVM.IEEEFloat.subU,
      FVM.IEEEFloat.mulU, FVM.IEEEFloat.divU, FP.ofCore, FP.nanRes, preferredNaN_double]
  · cases op <;> simp only [FVM.IEEEFloat.add, FVM.IEEEFloat.sub, FVM.IEEEFloat.mul, FVM.IEEEFloat.div,
      FVM.IEEEFloat.Out.ofOp, hu y hy] <;>
    generalize FVM.IEEEFloat.unpack FTy.double.fmt (FP.core FTy.double x) = u <;>
    cases u <;> simp [FVM.IEEEFloat.Out.ofOp, FOp.lop, FVM.IEEEFloat.addU, FVM.IEEEFloat.subU,
      FVM.IEEEFloat.mulU, FVM.IEEEFloat.divU, FP.ofCore, FP.nanRes, preferredNaN_double]

theorem decCand_eraseDups_head {w : Nat} [BEq (BitVec w)] (a : BitVec w) (as : List (BitVec w)) :
    decCand (a :: as).eraseDups 0 = .val a := by
  rw [List.eraseDups_cons]; rfl

theorem cands_nan (op : FOp) (x y : BitVec 64)
    (h : (FP.isNaN .double x || FP.isNaN .double y) = true) :
    decCand (fbinCands .preferred op.lop {} .double x y) 0 = .val preferred := by
  have hr := bits_nan op x y h
  have e : fbinCands .preferred op.lop {} .double x y =
      (FP.Res.cands (op.lop.bits .preferred .double x y)).eraseDups := by
    simp only [fbinCands, flagCands, nszOpd]
    simp only [List.flatMap, Bool.false_and, Bool.false_eq_true, if_false, Bool.or_false,
      List.map, List.flatten, List.append_nil]
    simp only [List.append_eq, List.append_nil, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil]
  rw [e, hr]
  exact decCand_eraseDups_head _ _

theorem fabs_or_fneg (z : BitVec 64) : z = FP.fabs z ∨ z = FP.fneg (FP.fabs z) := by
  have h1 := Float.F64.fabs_toNat z
  have h3 := Float.F64.fneg_toNat (FP.fabs z)
  have hz := z.isLt
  by_cases hs : z.toNat < 2 ^ 63
  · left; apply BitVec.eq_of_toNat_eq; rw [h1]; omega
  · right; apply BitVec.eq_of_toNat_eq; rw [h3, h1]
    have : z.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
    rw [if_pos this]; omega

theorem nan_mem_nanCands {z : BitVec FTy.double.width} {ins : List (BitVec FTy.double.width)}
    (hz : z ∈ ins) (hn : FP.isNaN .double z = true) : z ∈ FP.nanCands .double ins := by
  unfold FP.nanCands
  simp only []
  rw [List.mem_eraseDups, List.mem_filter]
  refine ⟨?_, hn⟩
  rw [List.mem_flatMap]
  refine ⟨z, ?_, ?_⟩
  · apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    exact ⟨z, List.mem_filter.mpr ⟨hz, hn⟩, by simp⟩
  · rcases fabs_or_fneg z with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))

theorem cands_nan_eq (op : FOp) (x y : BitVec 64)
    (h : (FP.isNaN .double x || FP.isNaN .double y) = true) :
    fbinCands .preferred op.lop {} .double x y =
      (preferred :: (FP.nanCands .double [x, y]).filter (· != preferred)).eraseDups := by
  have e : fbinCands .preferred op.lop {} .double x y =
      (FP.Res.cands (op.lop.bits .preferred .double x y)).eraseDups := by
    simp only [fbinCands, flagCands, nszOpd]
    simp only [List.flatMap, Bool.false_and, Bool.false_eq_true, if_false, Bool.or_false,
      List.map, List.flatten, List.append_nil]
    simp only [List.append_eq, List.append_nil, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil]
  rw [e, bits_nan op x y h]; rfl

/-- On a NaN operand, Vellvm's NaN (the first NaN operand, `opV_nan`) is one of LLVM2Lean's
candidates. -/
theorem pick_reach (cs : List (BitVec 64)) (s : St) {x : BitVec 64} (hx : x ∈ cs) :
    haveI : Who := Who.main
    ∃ o : FVM.Orc, runM o (Val.int 64 <$> pick {} cs) s = .ok (.int 64 (.val x)) := by
  obtain ⟨n, hn⟩ := decCand_surj hx
  refine ⟨⟨fun _ => n, fun _ => 0⟩, ?_⟩
  unfold runM pick
  by_cases h : ((({} : FpCfg).reads == FpReads.always) || decide (2 ≤ cs.length)) = true
  · rw [if_pos h]
    show Except.ok (Val.int 64 (decCand cs n)) = _
    rw [hn]
  · rw [if_neg h]
    show Except.ok (Val.int 64 (decCand cs 0)) = _
    have hl : cs.length < 2 := by simp at h; omega
    match cs, hl, hx with
    | [c], _, hx => rw [List.mem_singleton.mp hx]; rfl

theorem mem_eraseDups64 {a : BitVec 64} {l : List (BitVec 64)} : a ∈ l.eraseDups ↔ a ∈ l :=
  List.mem_eraseDups

theorem first_nan_mem (op : FOp) (x y : BitVec FTy.double.width)
    (h : (FP.isNaN .double x || FP.isNaN .double y) = true) :
    (if FP.isNaN .double x then x else y) ∈ fbinCands .preferred op.lop {} .double x y := by
  rw [cands_nan_eq op x y h]
  refine (mem_eraseDups64 (a := (if FP.isNaN .double x then x else y))
    (l := preferred :: (FP.nanCands .double [x, y]).filter (· != preferred))).mpr ?_
  have hn : FP.isNaN .double (if FP.isNaN .double x then x else y) = true := by
    by_cases hx : FP.isNaN .double x = true
    · simp [hx]
    · simpa [hx] using h
  have hm : (if FP.isNaN .double x then x else y) ∈ [x, y] := by
    by_cases hx : FP.isNaN .double x = true <;> simp [hx]
  by_cases hp : (if FP.isNaN .double x then x else y) = preferred
  · exact List.mem_cons.mpr (Or.inl hp)
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨nan_mem_nanCands hm hn, bne_iff_ne.mpr hp⟩)

end

theorem opV_nan (op : FOp) (f g : Bits.binary64)
    (h : (Binary.is_nan 53 1024 f || Binary.is_nan 53 1024 g) = true) :
    eval_fop op.vop dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g)) =
      (EOU.raise_ret (.DVALUE_Base (.DVALUE_Double (if Binary.is_nan 53 1024 f then f else g))) : EOU dvalue) := by
  cases f <;> cases g <;> simp [Binary.is_nan] at h <;> cases op <;>
    simp [eval_fop, eval_fop_base, double_op, FOp.vop, Bits.b64_plus, Bits.b64_minus, Bits.b64_mult,
      Bits.b64_div, Binary.Bplus, Binary.Bminus, Binary.Bmult, Binary.Bdiv, Binary.BSN2B, Binary.B2BSN,
      BinarySingleNaN.Bplus, BinarySingleNaN.Bminus, BinarySingleNaN.Bmult, BinarySingleNaN.Bdiv,
      Bits.binop_nan_pl64, Binary.build_nan, Binary.Bsign, Binary.get_nan_pl, Binary.is_nan] <;> rfl

end Lemmas

/-- **D-0011, the characterisation** (proved: `fop_agree_iff`). For every `double` operation
`fadd`, `fsub`, `fmul`, `fdiv`, every pair of operands (as bits: all `2^64` patterns, NaNs
included) and every state, Vellvm's result and LLVM2Lean's at `Orc.zero` (notion E2) are related
(`ResultRel.Strict`, both in scope) **iff** `cond` fails.

This is stated as a `Prop`. On non-NaN operands its proof uses the rounding bridge (Flocq's
`Bplus` … at `mode_NE` against FVM's `IEEEFloat`, `FloatRound.bits64`). -/
def FopAgreeIff : Prop :=
  ∀ (op : FOp) (s : St) (x y : BitVec 64),
    ResultRel.Strict PtrMap.empty dtD (opV op x y) (opL op s x y) ↔ cond x y = false

/-- The characterisation (notion E2, at `Orc.zero`) on Vellvm's and LLVM2Lean's values as the value
bridge relates them (`ValRel`), poison included (proved: `fop_agree_iff_val`, from `FopAgreeIff` by
`fop_agree_iff_val_of`). -/
def FopAgreeIffVal : Prop :=
  ∀ (ι : PtrMap) (op : FOp) (s : St) (v₁ v₂ : dvalue) (a b : Val),
    ValRel ι dtD v₁ a → ValRel ι dtD v₂ b →
    (ResultRel.Strict ι dtD (eval_fop op.vop dtD v₁ v₂) (stepL FVM.Orc.zero op s a b) ↔
      ∀ x y, a = .int 64 (.val x) → b = .int 64 (.val y) → cond x y = false)

/-- **E3, part 1**: Vellvm's result is one of LLVM2Lean's candidates (proved: `vellvm_mem_cands`). -/
def VellvmMemCands : Prop :=
  ∀ (op : FOp) (x y : BitVec 64),
    ∃ f, opV op x y = .raise_ret (.DVALUE_Base (.DVALUE_Double f)) ∧
      toBits64 f ∈ fbinCands .preferred op.lop {} .double x y

/-- **E3, part 2**: some oracle reaches Vellvm's result (proved: `e3_reach`, from `VellvmMemCands` by
`e3_reach_of_vellvm_mem_cands`). -/
def E3Reach : Prop :=
  ∀ (op : FOp) (s : St) (x y : BitVec 64),
    ∃ o : FVM.Orc, ResultRel.Strict PtrMap.empty dtD (opV op x y)
      (stepL o op s (.int 64 (.val x)) (.int 64 (.val y)))

/-- The same (notion E2, at `Orc.zero`), restricted to a NaN operand: provable without the rounding
bridge (proof plan). -/
theorem nan_operand_agree_iff (op : FOp) (s : St) (x y : BitVec 64)
    (h : LLVM2Lean.IR.FP.isNaN .double x || LLVM2Lean.IR.FP.isNaN .double y) :
    ResultRel.Strict PtrMap.empty dtD (opV op x y) (opL op s x y) ↔ cond x y = false := by
  have hv := opV_nan op (ofBits64 x) (ofBits64 y) (by simpa only [isNaN_ofBits64] using h)
  rw [opV, dbl, dbl, hv, opL_eq]
  erw [cands_nan op x y h]
  refine (strict_double_iff _ _ preferred).trans ?_
  rw [cond]
  simp only [isNaN_ofBits64]
  by_cases hx : LLVM2Lean.IR.FP.isNaN .double x = true
  · simp [hx, Float.toBits64_ofBits64]
  · have hy : LLVM2Lean.IR.FP.isNaN .double y = true := by simpa [hx] using h
    simp [hx, hy, Float.toBits64_ofBits64]

/-! ## Parts proved without the rounding bridge

`FopAgreeIff`, `FopAgreeIffVal`, `VellvmMemCands` and `E3Reach` need, on non-NaN operands, the
agreement of Flocq's rounding with FVM's (used for the full forms). Proved here without it: the
NaN-operand restriction of the E3 pair, and the reductions of `E3Reach` to `VellvmMemCands` and of
`FopAgreeIffVal` to `FopAgreeIff`. -/

/-- **E3 from membership**: when Vellvm's result is a `double` among LLVM2Lean's candidates, some
oracle reaches it. -/
theorem e3_reach_of_mem (op : FOp) (s : St) (x y : BitVec 64)
    (h : ∃ f, opV op x y = .raise_ret (.DVALUE_Base (.DVALUE_Double f)) ∧
      toBits64 f ∈ fbinCands .preferred op.lop {} .double x y) :
    ∃ o : FVM.Orc, ResultRel.Strict PtrMap.empty dtD (opV op x y)
      (stepL o op s (.int 64 (.val x)) (.int 64 (.val y))) := by
  obtain ⟨f, hf, hm⟩ := h
  obtain ⟨o, ho⟩ := pick_reach _ s hm
  refine ⟨o, ?_⟩
  rw [hf]
  have e : stepL o op s (.int 64 (.val x)) (.int 64 (.val y)) = .ok (.int 64 (.val (toBits64 f))) := by
    unfold stepL; rw [fbinVal_eq]; exact ho
  rw [e]
  exact (strict_double_iff _ _ _).mpr rfl

/-- **E3, part 1, on a NaN operand**: Vellvm's NaN, the first NaN operand, is one of LLVM2Lean's
candidates. -/
theorem nan_vellvm_mem_cands (op : FOp) (x y : BitVec 64)
    (h : LLVM2Lean.IR.FP.isNaN .double x || LLVM2Lean.IR.FP.isNaN .double y) :
    ∃ f, opV op x y = .raise_ret (.DVALUE_Base (.DVALUE_Double f)) ∧
      toBits64 f ∈ fbinCands .preferred op.lop {} .double x y := by
  have hv := opV_nan op (ofBits64 x) (ofBits64 y) (by simpa only [isNaN_ofBits64] using h)
  refine ⟨_, hv, ?_⟩
  have hm := first_nan_mem op x y h
  simp only [isNaN_ofBits64]
  by_cases hx : LLVM2Lean.IR.FP.isNaN .double x = true
  · simp only [hx, if_true] at hm ⊢; rw [Float.toBits64_ofBits64]; exact hm
  · simp only [hx, Bool.false_eq_true, if_false] at hm ⊢; rw [Float.toBits64_ofBits64]; exact hm

/-- **E3, part 2, on a NaN operand**: some oracle reaches Vellvm's result. -/
theorem nan_e3_reach (op : FOp) (s : St) (x y : BitVec 64)
    (h : LLVM2Lean.IR.FP.isNaN .double x || LLVM2Lean.IR.FP.isNaN .double y) :
    ∃ o : FVM.Orc, ResultRel.Strict PtrMap.empty dtD (opV op x y)
      (stepL o op s (.int 64 (.val x)) (.int 64 (.val y))) :=
  e3_reach_of_mem op s x y (nan_vellvm_mem_cands op x y h)

/-! ## Every oracle

`pick` resolves the candidate set through the oracle, so the difference is stated for **every**
oracle: on a NaN operand, LLVM2Lean's result at oracle `o` is related to Vellvm's iff the candidate
`pick` takes at `o` is Vellvm's NaN (`nan_oracle_agree_iff`). `nan_operand_agree_iff` is its
instance at `Orc.zero` (E2). `pick_oracle` and `stepL_oracle` reduce `runM` to the candidate list;
they are stated to make swapping in a shared `runMG` (`Equiv/Ops/MG.lean`) mechanical. -/

section Oracle
open LLVM2Lean.IR

/-- The candidate index `pick {}` reads from oracle `o` in state `s` (`pick_run`,
`Spec/Float/Pick.lean:41-44`): the oracle's answer when there are two candidates or more, else 0. -/
def pickIdx (o : FVM.Orc) (s : St) (cs : List (BitVec 64)) : Nat :=
  if 2 ≤ cs.length then o.int s.ticks.int else 0

theorem pick_oracle (o : FVM.Orc) (cs : List (BitVec 64)) (s : St) :
    haveI : Who := Who.main
    runM o (Val.int 64 <$> pick {} cs) s = .ok (.int 64 (decCand cs (pickIdx o s cs))) := by
  unfold runM pick pickIdx
  by_cases h : ((({} : FpCfg).reads == FpReads.always) || decide (2 ≤ cs.length)) = true
  · have h2 : 2 ≤ cs.length := by simpa using h
    rw [if_pos h, if_pos h2]; rfl
  · have h2 : ¬ 2 ≤ cs.length := by simpa using h
    rw [if_neg h, if_neg h2]; rfl

/-- LLVM2Lean's step at any oracle: the candidate `pick` takes. -/
theorem stepL_oracle (o : FVM.Orc) (op : FOp) (s : St) (x y : BitVec 64) :
    stepL o op s (.int 64 (.val x)) (.int 64 (.val y)) =
      .ok (.int 64 (decCand (fbinCands .preferred op.lop {} .double x y)
        (pickIdx o s (fbinCands .preferred op.lop {} .double x y)))) := by
  unfold stepL; rw [fbinVal_eq]; exact pick_oracle _ _ _

/-- `ResultRel.Strict` between a Vellvm `double` and an LLVM2Lean 64-bit result: the result is that
`double`'s bits (poison is not related). -/
theorem strict_double_pval (ι : PtrMap) (f : Bits.binary64) (r : PVal 64) :
    ResultRel.Strict ι dtD (.raise_ret (.DVALUE_Base (.DVALUE_Double f))) (.ok (.int 64 r)) ↔
      r = .val (toBits64 f) := by
  cases r with
  | val b => rw [strict_double_iff]; simp [eq_comm]
  | poison =>
    simp only [reduceCtorEq, iff_false]
    rw [← resultRelStrict?_iff]
    simp only [resultRelStrict?, valRel?, baseRel?]
    simp

/-- **On a NaN operand, at every oracle**: Vellvm's and LLVM2Lean's results are related
(`ResultRel.Strict`) iff the candidate that `pick` takes at `o` is Vellvm's NaN, the first NaN
operand unchanged. With `nan_operand_agree_iff` (`o = Orc.zero`, E2) and `nan_e3_reach` (some
`o`, E3), this states the difference for each oracle. -/
theorem nan_oracle_agree_iff (o : FVM.Orc) (op : FOp) (s : St) (x y : BitVec 64)
    (h : LLVM2Lean.IR.FP.isNaN .double x || LLVM2Lean.IR.FP.isNaN .double y) :
    ResultRel.Strict PtrMap.empty dtD (opV op x y)
        (stepL o op s (.int 64 (.val x)) (.int 64 (.val y))) ↔
      decCand (fbinCands .preferred op.lop {} .double x y)
          (pickIdx o s (fbinCands .preferred op.lop {} .double x y)) =
        .val (if LLVM2Lean.IR.FP.isNaN .double x then x else y) := by
  have hv := opV_nan op (ofBits64 x) (ofBits64 y) (by simpa only [isNaN_ofBits64] using h)
  rw [opV, dbl, dbl, hv, stepL_oracle, strict_double_pval]
  simp only [isNaN_ofBits64]
  by_cases hx : LLVM2Lean.IR.FP.isNaN .double x = true
  · simp only [hx, if_true, Float.toBits64_ofBits64]; rfl
  · simp only [hx, Bool.false_eq_true, if_false, Float.toBits64_ofBits64]; rfl

end Oracle

/-- The value bridge at `double` names one of two shapes: a `double` and its bits, or poison. -/
theorem valRel_dtD {ι : PtrMap} {v : dvalue} {a : Val} (h : ValRel ι dtD v a) :
    (∃ f, v = .DVALUE_Base (.DVALUE_Double f) ∧ a = .int 64 (.val (toBits64 f))) ∨
      (v = .DVALUE_Base .DVALUE_Poison ∧ a = .int 64 .poison) := by
  cases h with
  | double f => exact Or.inl ⟨f, rfl, rfl⟩
  | poison _ t ht =>
    simp only [dtD, toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht
    subst ht; exact Or.inr ⟨rfl, rfl⟩

/-- LLVM2Lean's step with a poison operand: poison (no candidate). -/
theorem stepL_poison (o : FVM.Orc) (op : FOp) (s : St) (a b : Val)
    (h : (a = .int 64 .poison ∧ ∃ y, b = .int 64 y) ∨ (∃ x, a = .int 64 x) ∧ b = .int 64 .poison) :
    stepL o op s a b = .ok (.int 64 .poison) := by
  rcases h with ⟨rfl, y, rfl⟩ | ⟨⟨x, rfl⟩, rfl⟩
  · rfl
  · cases x <;> rfl

/-- **The value form from the characterisation** (notion E2, at `Orc.zero`): the poison cases are
proved here, and the others are `FopAgreeIff`'s. -/
theorem fop_agree_iff_val_of (H : FopAgreeIff)
    (ι : PtrMap) (op : FOp) (s : St) (v₁ v₂ : dvalue) (a b : Val)
    (h₁ : ValRel ι dtD v₁ a) (h₂ : ValRel ι dtD v₂ b) :
    ResultRel.Strict ι dtD (eval_fop op.vop dtD v₁ v₂) (stepL FVM.Orc.zero op s a b) ↔
      ∀ x y, a = .int 64 (.val x) → b = .int 64 (.val y) → cond x y = false := by
  have hP : ResultRel.Strict ι dtD (.raise_ret (.DVALUE_Base .DVALUE_Poison)) (.ok (.int 64 .poison)) :=
    .val _ _ (.poison dtD (.fp .double) rfl)
  rcases valRel_dtD h₁ with ⟨f, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases valRel_dtD h₂ with ⟨g, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨r, hr⟩ : ∃ r, eval_fop op.vop dtD (.DVALUE_Base (.DVALUE_Double f))
        (.DVALUE_Base (.DVALUE_Double g)) = .raise_ret (.DVALUE_Base (.DVALUE_Double r)) := by
      cases op <;> exact ⟨_, rfl⟩
    have e := H op s (toBits64 f) (toBits64 g)
    simp only [opV, opL, dbl, Float.ofBits64_toBits64] at e
    rw [hr] at e ⊢
    obtain ⟨c, hc⟩ : ∃ c, stepL FVM.Orc.zero op s (.int 64 (.val (toBits64 f)))
        (.int 64 (.val (toBits64 g))) = .ok (.int 64 c) := ⟨_, opL_eq op s _ _⟩
    rw [hc] at e ⊢
    have hι : ResultRel.Strict ι dtD (.raise_ret (.DVALUE_Base (.DVALUE_Double r))) (.ok (.int 64 c)) ↔
        ResultRel.Strict PtrMap.empty dtD (.raise_ret (.DVALUE_Base (.DVALUE_Double r)))
          (.ok (.int 64 c)) := by
      cases c with
      | val b => rw [strict_double_iff, strict_double_iff]
      | poison =>
        constructor <;> intro h <;> cases h with
        | val _ _ h' => cases h'
    rw [hι, e]
    constructor
    · intro hc x y hx hy
      cases hx; cases hy; exact hc
    · intro h; exact h _ _ rfl rfl
  · rw [stepL_poison _ _ _ _ _ (Or.inr ⟨⟨_, rfl⟩, rfl⟩)]
    refine ⟨fun _ x y _ hb => ?_, fun _ => ?_⟩
    · cases hb
    · cases op <;> exact hP
  · rw [stepL_poison _ _ _ _ _ (Or.inl ⟨rfl, _, rfl⟩)]
    refine ⟨fun _ x y ha _ => ?_, fun _ => ?_⟩
    · cases ha
    · cases op <;> exact hP
  · rw [stepL_poison _ _ _ _ _ (Or.inl ⟨rfl, _, rfl⟩)]
    refine ⟨fun _ x y ha _ => ?_, fun _ => ?_⟩
    · cases ha
    · cases op <;> exact hP

/-- The value form follows from the characterisation. -/
theorem fopAgreeIffVal_of (H : FopAgreeIff) : FopAgreeIffVal :=
  fun ι op s _ _ _ _ h₁ h₂ => fop_agree_iff_val_of H ι op s _ _ _ _ h₁ h₂

/-- E3 follows from Vellvm's membership in the candidates. -/
theorem e3_reach_of_vellvm_mem_cands (H : VellvmMemCands) : E3Reach :=
  fun op s x y => e3_reach_of_mem op s x y (H op x y)

/-! ## The full forms, with the rounding bridge (`Equiv/Ops/FloatRound.lean`)

On operands that are not NaNs, `FloatRound.bits64` gives LLVM2Lean's `FBinOp.bits` on the encodings
of `f`, `g` as the encoding of Vellvm's `op.v64 f g` (Flocq at `mode_NE`) when that is not a NaN,
and as `FP.nanRes` when it is. Vellvm's NaN is then `binop_nan_pl64 f g` (`FloatRound.nan64`), the
default NaN when no operand is a NaN (`binop_nan_pl64_none`), whose bits are the preferred NaN
(`default64`). So `cond` is false and the results agree; with `nan_operand_agree_iff` this proves
`FopAgreeIff`. -/

section Full
open Equiv.Ops.FloatRound (AOp)

/-- The rounding bridge's name of the operation. -/
def FOp.a : FOp → AOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

theorem FOp.lop_a (op : FOp) : op.lop = op.a.l := by cases op <;> rfl

theorem opV_v64 (op : FOp) (f g : Bits.binary64) :
    eval_fop op.vop dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g)) =
      (EOU.raise_ret (.DVALUE_Base (.DVALUE_Double (op.a.v64 f g))) : EOU dvalue) := by
  cases op <;> rfl

theorem fbinCands_bits (op : FOp) (x y : BitVec 64) :
    fbinCands .preferred op.lop {} .double x y =
      (LLVM2Lean.IR.FP.Res.cands (op.lop.bits .preferred .double x y)).eraseDups := by
  simp only [fbinCands, LLVM2Lean.IR.flagCands, LLVM2Lean.IR.nszOpd]
  simp only [List.flatMap, Bool.false_and, Bool.false_eq_true, ite_false, Bool.or_false,
    List.map, List.flatten]
  simp only [List.append_eq, List.append_nil, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil]

theorem cands_v64 (op : FOp) (f g : Bits.binary64) :
    fbinCands .preferred op.lop {} .double (toBits64 f) (toBits64 g) =
      (LLVM2Lean.IR.FP.Res.cands (if Binary.is_nan 53 1024 (op.a.v64 f g) then
        LLVM2Lean.IR.FP.nanRes .preferred .double [toBits64 f, toBits64 g]
      else .bits (toBits64 (op.a.v64 f g)))).eraseDups := by
  rw [fbinCands_bits, FOp.lop_a, FloatRound.bits64]

theorem dbl_toBits64 (f : Bits.binary64) : dbl (toBits64 f) = .DVALUE_Base (.DVALUE_Double f) := by
  rw [dbl, Float.ofBits64_toBits64]

/-- **D-0011, the characterisation (notion E2, at `Orc.zero`), proved**: for every `double` operation,
every pair of operands and every state, the results are related iff `cond` fails. -/
theorem fop_agree_iff : FopAgreeIff := by
  intro op s x y
  by_cases h : (LLVM2Lean.IR.FP.isNaN .double x || LLVM2Lean.IR.FP.isNaN .double y) = true
  · exact nan_operand_agree_iff op s x y h
  have hx : LLVM2Lean.IR.FP.isNaN .double x = false := by simp_all
  have hy : LLVM2Lean.IR.FP.isNaN .double y = false := by simp_all
  have hc : cond x y = false := by simp [cond, hx, hy]
  simp only [hc, iff_true]
  obtain ⟨f, rfl⟩ : ∃ f, x = toBits64 f := ⟨ofBits64 x, (Float.toBits64_ofBits64 x).symm⟩
  obtain ⟨g, rfl⟩ : ∃ g, y = toBits64 g := ⟨ofBits64 y, (Float.toBits64_ofBits64 y).symm⟩
  rw [Float.isNaN_toBits64] at hx hy
  rw [opV, dbl_toBits64, dbl_toBits64, opV_v64, opL_eq, cands_v64]
  by_cases hn : Binary.is_nan 53 1024 (op.a.v64 f g) = true
  · simp only [hn, ↓reduceIte]
    have e : LLVM2Lean.IR.decCand (LLVM2Lean.IR.FP.Res.cands
        (LLVM2Lean.IR.FP.nanRes .preferred .double [toBits64 f, toBits64 g])).eraseDups 0 =
        PVal.val (toBits64 (op.a.v64 f g)) := by
      rw [FloatRound.nan64 op.a f g hn, FloatRound.Proofs.binop_nan_pl64_none f g hx hy,
        FloatRound.Proofs.default64]
      simp only [LLVM2Lean.IR.FP.nanRes, LLVM2Lean.IR.FP.Res.cands]
      exact decCand_eraseDups_head _ _
    erw [e]; exact (strict_double_iff _ _ _).mpr rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have e : LLVM2Lean.IR.decCand (LLVM2Lean.IR.FP.Res.cands
        (.bits (toBits64 (op.a.v64 f g)) : LLVM2Lean.IR.FP.Res 64)).eraseDups 0 =
        PVal.val (toBits64 (op.a.v64 f g)) := rfl
    erw [e]; exact (strict_double_iff _ _ _).mpr rfl

/-- **E3, part 1, proved**: Vellvm's result is always one of LLVM2Lean's candidates. -/
theorem vellvm_mem_cands : VellvmMemCands := by
  intro op x y
  obtain ⟨f, rfl⟩ : ∃ f, x = toBits64 f := ⟨ofBits64 x, (Float.toBits64_ofBits64 x).symm⟩
  obtain ⟨g, rfl⟩ : ∃ g, y = toBits64 g := ⟨ofBits64 y, (Float.toBits64_ofBits64 y).symm⟩
  refine ⟨op.a.v64 f g, by rw [opV, dbl_toBits64, dbl_toBits64, opV_v64], ?_⟩
  rw [cands_v64]
  refine mem_eraseDups64.mpr ?_
  by_cases hn : Binary.is_nan 53 1024 (op.a.v64 f g) = true
  · simp only [hn, ↓reduceIte]
    have hm := FloatRound.nan64_mem .preferred f g
    rw [← FloatRound.nan64 op.a f g hn] at hm
    exact hm
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact List.mem_singleton_self _

/-- **E3, part 2, proved**: for every operation, operands and state, some oracle reaches Vellvm's
result. -/
theorem e3_reach : E3Reach := e3_reach_of_vellvm_mem_cands vellvm_mem_cands

/-- The value form (notion E2, poison included), proved. -/
theorem fop_agree_iff_val : FopAgreeIffVal := fopAgreeIffVal_of fop_agree_iff

end Full

/-! ## Non-vacuity and mutations, in the kernel (`decide +kernel`)

`cond` holds on some inputs and fails on others. The program's case (D-0011.ll:
`fadd double 0x7FF0000000000001, 3.14`) is a disagreement. Each example evaluates both entry
operations in the kernel, with no `sorry`. -/

/-- The checker of the relation on these operations. -/
def agree? (op : FOp) (s : St) (x y : BitVec 64) : Bool :=
  resultRelStrict? PtrMap.empty dtD (opV op x y) (opL op s x y)

/-- A state: the empty memory. Every state gives the same results (`Orc.zero` answers 0 at every
counter). -/
def s0 : St := { mem := default }

/-- D-0011.ll: `fadd double 0x7FF0000000000001, 3.14`, a signalling NaN: they disagree, and `cond`
holds. -/
example : agree? .add s0 0x7FF0000000000001#64 0x40091EB851EB851F#64 = false ∧
    cond 0x7FF0000000000001#64 0x40091EB851EB851F#64 = true := by decide +kernel

/-- Mutation: the preferred NaN as the operand: they agree, `cond` fails. -/
example : agree? .add s0 0x7FF8000000000000#64 0x40091EB851EB851F#64 = true ∧
    cond 0x7FF8000000000000#64 0x40091EB851EB851F#64 = false := by decide +kernel

/-- Mutation: a negative quiet NaN second operand: they disagree on the sign. -/
example : agree? .mul s0 0x3FF0000000000000#64 0xFFF8000000000000#64 = false ∧
    cond 0x3FF0000000000000#64 0xFFF8000000000000#64 = true := by decide +kernel

/-- Mutation: `1 + 3.14`, no NaN: they agree. -/
example : agree? .add s0 0x3FF0000000000000#64 0x40091EB851EB851F#64 = true := by decide +kernel

/-- Mutation: `+∞ + −∞`, an invalid operation: both return the preferred NaN. -/
example : agree? .add s0 0x7FF0000000000000#64 0xFFF0000000000000#64 = true ∧
    cond 0x7FF0000000000000#64 0xFFF0000000000000#64 = false := by decide +kernel

/-- Mutation: `0 / 0`: both return the preferred NaN. -/
example : agree? .div s0 0#64 0#64 = true := by decide +kernel

/-- Mutation: two NaNs, the first one preferred, the second signalling: Vellvm takes the first, so
they agree. -/
example : agree? .sub s0 0x7FF8000000000000#64 0x7FF0000000000001#64 = true ∧
    cond 0x7FF8000000000000#64 0x7FF0000000000001#64 = false := by decide +kernel

/-- Mutation: two NaNs, the first signalling, the second preferred: Vellvm takes the first, so they
disagree although an operand is preferred. -/
example : agree? .add s0 0x7FF0000000000001#64 0x7FF8000000000000#64 = false ∧
    cond 0x7FF0000000000001#64 0x7FF8000000000000#64 = true := by decide +kernel

end Equiv.Differences.D0011
