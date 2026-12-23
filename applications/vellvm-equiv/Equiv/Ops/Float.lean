import Equiv.Ops.MG
import Equiv.Ops.FloatRound
import Equiv.Ops.Result

/-!
# Floating-point operations: `fadd` … `frem`, `fneg`, `fcmp`

Vellvm: `eval_fop` (`Vellvm/Semantics/DynamicValues.lean:975`) through `eval_fop_base` (`:960`) and
`double_op` / `float_op` (`:940-954`, Flocq at `mode_NE`); `eval_fneg` (`:1002`, `Float.neg`);
`eval_fcmp` (`:1077`) through `double_cmp` / `float_cmp` (`:1025-1063`). Vellvm ignores fast-math
flags (`Denotation.lean:312`, `OP_FBinop fop _`).
LLVM2Lean: `fbinVal`, `fnegVal`, `fcmpVal` (`LLVM2Lean/IR/Sem/Float.lean:227-257`) in `MG H`, run at
an oracle `o` by `runMG` (`Equiv/Ops/MG.lean`). `Inst.exec` runs `fbinCVal … contr`, which is
`fbinVal` when the instruction has no contraction (`fbinCVal_nil`, by `rfl`): **the main statements
below are about `contr = []`**. With contractions (`contract` on an `fmul`→`fadd`/`fsub` chain, which
LLVM2Lean's `elabFmf` accepts and Vellvm ignores), `fbinC_reach64/32` (E3) show Vellvm's unfused result
is still one of LLVM2Lean's (`FVM.either`'s own branch), under the hypothesis that the contraction
lists are computed without an oracle read (`OracleFree`; `oracleFree_plain` for the plain shape).
E1 fails there: the fused branch returns `fma` rounded once, which Vellvm never computes, a
difference: **D-0040** (both-allowed; section "Contractions").

The values are related by `ValRel`: `DVALUE_Double f` with `.int 64 (.val (toBits64 f))`
(`= toBits64 f`, `Equiv.Bridge.Float.toBits64_eq_ofInt`), `DVALUE_Float f` with `.int 32 …`, poison
with poison. Results by `ResultRel.Strict` (both sides in scope, `Equiv/Ops/Result.lean`).

## Statements (per format: `…64` at `double`, `…32` at `float`)

The evidence kind is in each name's docstring:

* `fbin_agree64` (**E1**): no fast-math flag, Vellvm's result not a NaN (poison operands included):
  at **every** oracle LLVM2Lean's result is related. Built on `FloatRound.bits64`.
* `fbin_nan64` (**exact NaN statement**): no fast-math flag, Vellvm's result a NaN: Vellvm returns
  `binop_nan_pl64 f g` (the first NaN operand, **unquieted**, else the default NaN), LLVM2Lean returns,
  at each oracle, one of the candidates of `FP.nanRes fp.nan .double [x, y]` (LangRef's set: either
  sign, preferred / quieted / unchanged payloads), every one of which is a NaN and is reached by some
  oracle; Vellvm's is among them. At `Orc.zero` with `.preferred` it is the preferred NaN, so the
  results differ there: **D-0011** (the sNaN `fadd` of `snan.ll`; class both-allowed), not weakened here.
* `fbin_reach64` (**E3**): flags `nsz` allowed, `nnan`/`ninf` excluded: for every pair of related
  operands some oracle gives a related result (Vellvm's value is one of LLVM2Lean's outcomes).
  `nnan`/`ninf` make LLVM2Lean poison on a NaN/infinite operand or result where Vellvm (which ignores
  them) computes: **D-0034**; no statement claims agreement there.
* `frem_noclaim64`: Vellvm raises an error on `frem` (`raise_error "unimplemented double operation"`,
  `:946`/`:954`): no claim (LLVM2Lean computes `FP.remU`). Class `scope`.
* `fneg_agree64` (**E1**, NaNs included): `Float.neg` flips the sign bit and keeps the payload, as
  `FP.fneg` does (`toBits64_neg`), so `fneg` agrees on every value at every oracle, without fast-math
  flags. `fneg_reach64` (**E3**) with `nsz` (then `-0.0` and `+0.0` are both allowed).
* `fcmp_agree64` (**E1**): all 16 predicates (`cmpPred`), `nsz` allowed (`fcmpVal` ignores it),
  `nnan`/`ninf` excluded (D-0034): deterministic on both sides and equal, NaN operands included.

## `float` literals

The `float 0x<16 digits>` narrowing is in
`Equiv/Ops/FloatLit.lean` (`float_lit_narrow`).

## Scope

* Vectors (`eval_fop` on `DTYPE_Array true`) are excluded here.
* `half`, `bfloat`, `fp128`, `x86_fp80`: Vellvm has no values of these formats (`dvalue_base` has
  `DVALUE_Float`/`DVALUE_Double` only), so no value is `ValRel`-related at them.
* Conversions (`fptrunc`, `fpext`, `fptosi`, …) and intrinsics are not here.

Names: `Z`, `positive` are Rocq's; no broad `open`.
-/

namespace Equiv.Ops.FOps

open Equiv.Bridge
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Ops (runMG PickRes fbinCandsP fcmpVal_run fcmpRes)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_fop eval_fneg eval_fcmp double_cmp)
open LLVM2Lean.IR (MG StG LHeap Outcome Val PVal FpCfg FFlags FTy FCmpPred fbinVal fnegVal fcmpVal)

attribute [local instance] IPZ IPZTheory

/-- Vellvm's `double` type. -/
abbrev dtD : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)
/-- Vellvm's `float` type. -/
abbrev dtF : dtyp := .DTYPE_Base (.DTYPE_FP .FP_float)
/-- Vellvm's `i1`, the type of `fcmp`'s result. -/
abbrev dtI1 : dtyp := .DTYPE_Base (.DTYPE_I 1)

/-- The `fcmp` predicate's LLVM2Lean name. -/
def cmpPred : Vellvm.Syntax.LLVMAst.fcmp → FCmpPred
  | .FFalse => .false | .FOeq => .oeq | .FOgt => .ogt | .FOge => .oge | .FOlt => .olt
  | .FOle => .ole | .FOne => .one | .FOrd => .ord | .FUno => .uno | .FUeq => .ueq
  | .FUgt => .ugt | .FUge => .uge | .FUlt => .ult | .FUle => .ule | .FUne => .une
  | .FTrue => .true

/-- Vellvm's result of a binary operation at `double` is a NaN (on two defined operands). -/
def NaNRes64 (op : AOp) (v₁ v₂ : dvalue) : Prop :=
  ∃ f g, v₁ = .DVALUE_Base (.DVALUE_Double f) ∧ v₂ = .DVALUE_Base (.DVALUE_Double g) ∧
    Binary.is_nan 53 1024 (op.v64 f g) = true

/-- The same at `float`. -/
def NaNRes32 (op : AOp) (v₁ v₂ : dvalue) : Prop :=
  ∃ f g, v₁ = .DVALUE_Base (.DVALUE_Float f) ∧ v₂ = .DVALUE_Base (.DVALUE_Float g) ∧
    Binary.is_nan 24 128 (op.v32 f g) = true


/-! ## Comparison: Flocq's `Bcompare` is core's `UnpackedFloat.compare` -/

section Compare

open Float.Model (UnpackedFloat)
open Vellvm.Semantics.DynamicValues (double_cmp float_cmp ordered64 ordered32 not_nan64 not_nan32)

private theorem pos_cc_eq (p q : positive) :
    Pos.compare_cont .Eq p q = Num.cmpOfOrdering (compare p.toNat q.toNat) :=
  Num.pos_compare_toNat p q

/-- Flocq's comparison is core's comparison of the unpacked values (`none` on a NaN). -/
theorem bcompare_eq {prec emax : Z} (f g : Binary.binary_float prec emax) :
    Binary.Bcompare prec emax f g
      = (UnpackedFloat.compare (Float.toUnpacked f) (Float.toUnpacked g)).map Num.cmpOfOrdering := by
  cases f with
  | B754_nan => cases g <;> rfl
  | B754_zero s => cases g with
    | B754_nan => rfl
    | B754_zero t => cases s <;> cases t <;> rfl
    | B754_infinity t => cases s <;> cases t <;> rfl
    | B754_finite t m e h => cases s <;> cases t <;> rfl
  | B754_infinity s => cases g with
    | B754_nan => cases s <;> rfl
    | B754_zero t => cases s <;> cases t <;> rfl
    | B754_infinity t => cases s <;> cases t <;> rfl
    | B754_finite t m e h => cases s <;> cases t <;> rfl
  | B754_finite s m e h => cases g with
    | B754_nan => cases s <;> rfl
    | B754_zero t => cases s <;> cases t <;> rfl
    | B754_infinity t => cases s <;> cases t <;> rfl
    | B754_finite t m' e' h' =>
      cases s <;> cases t
      all_goals simp only [Binary.Bcompare, Binary.B2BSN, BinarySingleNaN.Bcompare,
        BinarySingleNaN.B2SF, SpecFloat.SFcompare, Float.toUnpacked, UnpackedFloat.compare,
        Bool.false_eq_true, ite_false, ite_true, Option.map_some]
      all_goals first
        | rfl
        | (have hz := Num.Z_compare_toInt e e'
           rw [hz, pos_cc_eq]
           cases compare e.toInt e'.toInt <;> cases compare m.toNat m'.toNat <;> rfl)

private theorem compare_some (a b : UnpackedFloat) (ha : a ≠ .notANumber) (hb : b ≠ .notANumber) :
    ∃ r, UnpackedFloat.compare a b = some r := by
  cases a with
  | notANumber => exact absurd rfl ha
  | infinity s => cases b with
    | notANumber => exact absurd rfl hb
    | infinity t => exact ⟨_, rfl⟩
    | zero t => cases s <;> exact ⟨_, rfl⟩
    | finite t _ _ _ => cases s <;> exact ⟨_, rfl⟩
  | zero s => cases b with
    | notANumber => exact absurd rfl hb
    | infinity t => cases t <;> exact ⟨_, rfl⟩
    | zero t => exact ⟨_, rfl⟩
    | finite t _ _ _ => cases t <;> exact ⟨_, rfl⟩
  | finite s _ _ _ => cases b with
    | notANumber => exact absurd rfl hb
    | infinity t => cases s <;> cases t <;> exact ⟨_, rfl⟩
    | zero t => cases s <;> exact ⟨_, rfl⟩
    | finite t _ _ _ => cases s <;> cases t <;> exact ⟨_, rfl⟩

private theorem compare_none_iff {prec emax : Z} (x y : Binary.binary_float prec emax) :
    UnpackedFloat.compare (Float.toUnpacked x) (Float.toUnpacked y) = none ↔
      (!Binary.is_nan prec emax x && !Binary.is_nan prec emax y) = false := by
  have hx := Float.toUnpacked_eq_nan_iff x
  have hy := Float.toUnpacked_eq_nan_iff y
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false']
  rw [← hx, ← hy]
  constructor
  · intro h
    by_cases a : Float.toUnpacked x = .notANumber
    · exact .inl a
    by_cases b : Float.toUnpacked y = .notANumber
    · exact .inr b
    obtain ⟨r, hr⟩ := compare_some _ _ a b; rw [hr] at h; cases h
  · rintro (h | h) <;> rw [h] <;> cases Float.toUnpacked x <;> rfl

/-- Vellvm's `double` comparison is LLVM2Lean's `FCmpPred.bits`, all 16 predicates. -/
theorem double_cmp_eq (c : Vellvm.Syntax.LLVMAst.fcmp) (x y : Bits.binary64) :
    double_cmp c x y = if (cmpPred c).bits .double (toBits64 x) (toBits64 y)
      then dvalue_base.DVALUE_I 1 (Integers.one 1) else dvalue_base.DVALUE_I 1 (Integers.zero 1) := by
  have ho := compare_none_iff x y
  simp only [double_cmp, ordered64, not_nan64, Floats.Float.cmp, Floats.Float.compare, bcompare_eq,
    LLVM2Lean.IR.FCmpPred.bits, Float.unpack_toBits64]
  generalize UnpackedFloat.compare (Float.toUnpacked x) (Float.toUnpacked y) = o at ho ⊢
  generalize (!Binary.is_nan 53 1024 x && !Binary.is_nan 53 1024 y) = ord at ho ⊢
  cases o with
  | none =>
    have : ord = false := ho.mp rfl
    subst this; cases c <;> rfl
  | some r =>
    have : ord = true := by cases ord <;> simp_all
    subst this; cases c <;> cases r <;> rfl

/-- Vellvm's `float` comparison is LLVM2Lean's `FCmpPred.bits`, all 16 predicates. -/
theorem float_cmp_eq (c : Vellvm.Syntax.LLVMAst.fcmp) (x y : Bits.binary32) :
    float_cmp c x y = if (cmpPred c).bits .float (toBits32 x) (toBits32 y)
      then dvalue_base.DVALUE_I 1 (Integers.one 1) else dvalue_base.DVALUE_I 1 (Integers.zero 1) := by
  have ho := compare_none_iff x y
  simp only [float_cmp, ordered32, not_nan32, Floats.Float32.cmp, Floats.Float32.compare, bcompare_eq,
    LLVM2Lean.IR.FCmpPred.bits, Float.unpack_toBits32]
  generalize UnpackedFloat.compare (Float.toUnpacked x) (Float.toUnpacked y) = o at ho ⊢
  generalize (!Binary.is_nan 24 128 x && !Binary.is_nan 24 128 y) = ord at ho ⊢
  cases o with
  | none =>
    have : ord = false := ho.mp rfl
    subst this; cases c <;> rfl
  | some r =>
    have : ord = true := by cases ord <;> simp_all
    subst this; cases c <;> cases r <;> rfl

/-- The `i1` results. -/
theorem valRel_i1 (ι : PtrMap) (b : Bool) : ValRel ι dtI1
    (.DVALUE_Base (if b then dvalue_base.DVALUE_I 1 (Integers.one 1)
      else dvalue_base.DVALUE_I 1 (Integers.zero 1)))
    (.int 1 (.val (BitVec.ofBool b))) := by
  cases b
  · have := ValRel.int (ι := ι) 1 (Integers.zero 1)
    simp only [Int.toBV_zero] at this
    exact this
  · have := ValRel.int (ι := ι) 1 (Integers.one 1)
    simp only [Int.toBV_one] at this
    exact this

theorem valRel_i1_poison (ι : PtrMap) :
    ValRel ι dtI1 (.DVALUE_Base .DVALUE_Poison) (.int 1 .poison) :=
  .poison _ (.int 1) rfl

end Compare

/-! ## Helpers -/

section Helpers

private theorem pickRes_single {w : Nat} {b : BitVec w} {p : PVal w} (h : PickRes [b] p) : p = .val b := by
  rcases h with ⟨h, _⟩ | ⟨x, hx, rfl⟩
  · cases h
  · simp at hx; subst hx; rfl

private theorem pickRes_nil {w : Nat} {p : PVal w} (h : PickRes [] p) : p = .poison := by
  rcases h with ⟨_, rfl⟩ | ⟨x, hx, rfl⟩
  · rfl
  · cases hx

private theorem fbinCands_none (nd : LLVM2Lean.IR.NanDefault) (op : LLVM2Lean.IR.FBinOp) (f : FTy) (x y : BitVec f.width) :
    LLVM2Lean.IR.fbinCands nd op {} f x y = (op.bits nd f x y).cands.eraseDups := by
  simp [LLVM2Lean.IR.fbinCands, LLVM2Lean.IR.flagCands, LLVM2Lean.IR.nszOpd]

private theorem fbinCands_mem (nd : LLVM2Lean.IR.NanDefault) (op : LLVM2Lean.IR.FBinOp) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (f : FTy) (x y : BitVec f.width) {c : BitVec f.width}
    (hc : c ∈ (op.bits nd f x y).cands) : c ∈ LLVM2Lean.IR.fbinCands nd op fl f x y := by
  simp only [LLVM2Lean.IR.fbinCands, LLVM2Lean.IR.flagCands, hnnan, hninf, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ite_false, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  refine ⟨_, ⟨x, ?_, y, ?_, rfl⟩, hc⟩ <;>
  · unfold LLVM2Lean.IR.nszOpd; split <;> simp

private theorem eval_fop_double (op : AOp) (f g : Bits.binary64) :
    eval_fop op.v dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Double (op.v64 f g))) := by
  cases op <;> rfl

private theorem eval_fop_float (op : AOp) (f g : Bits.binary32) :
    eval_fop op.v dtF (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Float (op.v32 f g))) := by
  cases op <;> rfl

private theorem eraseDups_single {w : Nat} (b : BitVec w) : [b].eraseDups = [b] := by
  simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

private theorem poison64 (ι : PtrMap) : ValRel ι dtD (.DVALUE_Base .DVALUE_Poison) (.int 64 .poison) :=
  .poison _ (.fp .double) rfl

private theorem nanCands_isNaN {f : FTy} {ins : List (BitVec f.width)} {c : BitVec f.width}
    (h : c ∈ LLVM2Lean.IR.FP.nanCands f ins) : LLVM2Lean.IR.FP.isNaN f c = true := by
  unfold LLVM2Lean.IR.FP.nanCands at h
  simp only [List.mem_eraseDups, List.mem_filter] at h
  exact h.2

private theorem nanRes_isNaN (nd : LLVM2Lean.IR.NanDefault) (f : FTy) (ins : List (BitVec f.width))
    (hp : LLVM2Lean.IR.FP.isNaN f (LLVM2Lean.IR.FP.preferredNaN f) = true) {c : BitVec f.width}
    (h : c ∈ (LLVM2Lean.IR.FP.nanRes nd f ins).cands) : LLVM2Lean.IR.FP.isNaN f c = true := by
  unfold LLVM2Lean.IR.FP.nanRes at h
  simp only [LLVM2Lean.IR.FP.Res.cands, List.mem_cons, List.mem_filter] at h
  rcases h with rfl | ⟨h, -⟩
  · cases nd with
    | preferred => exact hp
    | propagate =>
      simp only
      split
      · rename_i hc; exact nanCands_isNaN (List.contains_iff_mem.1 hc)
      · exact hp
  · exact nanCands_isNaN h

private theorem v64_mem (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary64) :
    toBits64 (op.v64 f g) ∈ (LLVM2Lean.IR.FBinOp.bits op.l nd .double (toBits64 f) (toBits64 g)).cands := by
  erw [FloatRound.bits64 op nd f g]
  cases h : Binary.is_nan 53 1024 (op.v64 f g)
  · simp only [Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]; exact List.mem_singleton_self _
  · simp only [ite_true]; rw [FloatRound.nan64 op f g h]; exact FloatRound.nan64_mem nd f g

private theorem fnegCands_mem (fl : FFlags) (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (f : FTy)
    (x : BitVec f.width) : LLVM2Lean.IR.FP.fneg x ∈ LLVM2Lean.IR.fnegCands fl f x := by
  simp only [LLVM2Lean.IR.fnegCands, hnnan, hninf, Bool.false_and, Bool.or_false, Bool.false_eq_true,
    ite_false, List.mem_map]
  refine ⟨x, ?_, rfl⟩
  unfold LLVM2Lean.IR.nszOpd; split <;> simp

private theorem fnegCands_none (f : FTy) (x : BitVec f.width) :
    LLVM2Lean.IR.fnegCands {} f x = [LLVM2Lean.IR.FP.fneg x] := by
  simp [LLVM2Lean.IR.fnegCands, LLVM2Lean.IR.nszOpd]

private theorem poison32 (ι : PtrMap) : ValRel ι dtF (.DVALUE_Base .DVALUE_Poison) (.int 32 .poison) :=
  .poison _ (.fp .float) rfl

private theorem v32_mem (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary32) :
    toBits32 (op.v32 f g) ∈ (LLVM2Lean.IR.FBinOp.bits op.l nd .float (toBits32 f) (toBits32 g)).cands := by
  erw [FloatRound.bits32 op nd f g]
  cases h : Binary.is_nan 24 128 (op.v32 f g)
  · simp only [Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]; exact List.mem_singleton_self _
  · simp only [ite_true]; rw [FloatRound.nan32 op f g h]; exact FloatRound.nan32_mem nd f g

end Helpers

section Ops
variable {H : Type} [LHeap H]

/-! ## `fadd`, `fsub`, `fmul`, `fdiv` -/

/-- **E1, `double`.** Without fast-math flags, when Vellvm's result is not a NaN (or an operand is
poison), LLVM2Lean's result at every oracle is related to it. -/
theorem fbin_agree64 (ι : PtrMap) (op : AOp) (fp : FpCfg) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtD v₁ x₁) (h₂ : ValRel ι dtD v₂ x₂) (hn : ¬ NaNRes64 op v₁ v₂)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtD (eval_fop op.v dtD v₁ v₂) (runMG o (fbinVal fp op.l {} .double x₁ x₂) s) := by
  cases h₁ with
  | double f =>
    cases h₂ with
    | double g =>
      have hnan : Binary.is_nan 53 1024 (op.v64 f g) = false := by
        cases h : Binary.is_nan 53 1024 (op.v64 f g)
        · rfl
        · exact absurd ⟨f, g, rfl, rfl, h⟩ hn
      erw [fbinVal_run (H := H) fp op.l {} .double rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
        (fbinCandsP fp op.l {} .double (.val (toBits64 f)) (.val (toBits64 g))) o s
      erw [hr]
      have key : LLVM2Lean.IR.fbinCands fp.nan op.l {} .double (toBits64 f) (toBits64 g)
          = [toBits64 (op.v64 f g)] := by
        refine (fbinCands_none fp.nan op.l .double (toBits64 f) (toBits64 g)).trans ?_
        erw [FloatRound.bits64 op fp.nan f g]
        simp only [hnan, Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]
        exact eraseDups_single _
      simp only [fbinCandsP] at hp
      rw [key] at hp
      rw [pickRes_single hp, eval_fop_double]
      exact .val _ _ (.double _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fbinVal_run (H := H) fp op.l {} .double rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
        (fbinCandsP fp op.l {} .double (.val (toBits64 f)) .poison) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison64 ι)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | double g =>
      erw [fbinVal_run (H := H) fp op.l {} .double rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
        (fbinCandsP fp op.l {} .double .poison (.val (toBits64 g))) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison64 ι)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fbinVal_run (H := H) fp op.l {} .double rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
        (fbinCandsP fp op.l {} .double .poison .poison) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison64 ι)

/-- **E1, `float`.** -/
theorem fbin_agree32 (ι : PtrMap) (op : AOp) (fp : FpCfg) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtF v₁ x₁) (h₂ : ValRel ι dtF v₂ x₂) (hn : ¬ NaNRes32 op v₁ v₂)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtF (eval_fop op.v dtF v₁ v₂) (runMG o (fbinVal fp op.l {} .float x₁ x₂) s) := by
  cases h₁ with
  | float f =>
    cases h₂ with
    | float g =>
      have hnan : Binary.is_nan 24 128 (op.v32 f g) = false := by
        cases h : Binary.is_nan 24 128 (op.v32 f g)
        · rfl
        · exact absurd ⟨f, g, rfl, rfl, h⟩ hn
      erw [fbinVal_run (H := H) fp op.l {} .float rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
        (fbinCandsP fp op.l {} .float (.val (toBits32 f)) (.val (toBits32 g))) o s
      erw [hr]
      have key : LLVM2Lean.IR.fbinCands fp.nan op.l {} .float (toBits32 f) (toBits32 g)
          = [toBits32 (op.v32 f g)] := by
        refine (fbinCands_none fp.nan op.l .float (toBits32 f) (toBits32 g)).trans ?_
        erw [FloatRound.bits32 op fp.nan f g]
        simp only [hnan, Bool.false_eq_true, ite_false, LLVM2Lean.IR.FP.Res.cands]
        exact eraseDups_single _
      simp only [fbinCandsP] at hp
      rw [key] at hp
      rw [pickRes_single hp, eval_fop_float]
      exact .val _ _ (.float _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fbinVal_run (H := H) fp op.l {} .float rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
        (fbinCandsP fp op.l {} .float (.val (toBits32 f)) .poison) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison32 ι)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | float g =>
      erw [fbinVal_run (H := H) fp op.l {} .float rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
        (fbinCandsP fp op.l {} .float .poison (.val (toBits32 g))) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison32 ι)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fbinVal_run (H := H) fp op.l {} .float rfl]
      obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
        (fbinCandsP fp op.l {} .float .poison .poison) o s
      erw [hr]; rw [pickRes_nil hp]
      cases op <;> exact .val _ _ (poison32 ι)

/-- **The NaN results, exactly, `double`.** When Vellvm's result is a NaN: it is
`binop_nan_pl64 f g`; LLVM2Lean's result at every oracle is a candidate of `FP.nanRes`, each
candidate is a NaN and is the result at some oracle, and Vellvm's NaN is a candidate. (Which
candidate `Orc.zero` picks is D-0011's matter.) -/
theorem fbin_nan64 (op : AOp) (fp : FpCfg) (f g : Bits.binary64)
    (hn : Binary.is_nan 53 1024 (op.v64 f g) = true) (s : StG H) :
    eval_fop op.v dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Double (Bits.binop_nan_pl64 f g).1)) ∧
    (∀ o, ∃ c ∈ (LLVM2Lean.IR.FP.nanRes fp.nan .double [toBits64 f, toBits64 g]).cands,
      runMG o (fbinVal fp op.l {} .double (.int 64 (.val (toBits64 f))) (.int 64 (.val (toBits64 g)))) s
        = .ok (.int 64 (.val c))) ∧
    (∀ c ∈ (LLVM2Lean.IR.FP.nanRes fp.nan .double [toBits64 f, toBits64 g]).cands,
      LLVM2Lean.IR.FP.isNaN .double c = true ∧
      ∃ o, runMG o (fbinVal fp op.l {} .double (.int 64 (.val (toBits64 f))) (.int 64 (.val (toBits64 g)))) s
        = .ok (.int 64 (.val c))) ∧
    toBits64 (Bits.binop_nan_pl64 f g).1 ∈
      (LLVM2Lean.IR.FP.nanRes fp.nan .double [toBits64 f, toBits64 g]).cands := by
  have key : LLVM2Lean.IR.fbinCands fp.nan op.l {} .double (toBits64 f) (toBits64 g)
      = (LLVM2Lean.IR.FP.nanRes fp.nan .double [toBits64 f, toBits64 g]).cands.eraseDups := by
    refine (fbinCands_none fp.nan op.l .double (toBits64 f) (toBits64 g)).trans ?_
    erw [FloatRound.bits64 op fp.nan f g]
    simp only [hn, ite_true]
  refine ⟨?_, ?_, ?_, FloatRound.nan64_mem fp.nan f g⟩
  · rw [eval_fop_double, FloatRound.nan64 op f g hn]
  · intro o
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fbinVal_mem (H := H) fp op.l {} .double rfl
      (.val (toBits64 f)) (.val (toBits64 g)) o s
    simp only [fbinCandsP] at hp
    erw [key] at hp
    rcases hp with ⟨he, -⟩ | ⟨c, hc, rfl⟩
    · have := List.mem_eraseDups.2 (LLVM2Lean.IR.FP.Res.dflt_mem
        (LLVM2Lean.IR.FP.nanRes fp.nan .double [toBits64 f, toBits64 g]))
      rw [he] at this; cases this
    · exact ⟨c, List.mem_eraseDups.1 hc, hr⟩
  · intro c hc
    refine ⟨nanRes_isNaN fp.nan .double _ FloatRound.Proofs.pref64 hc, ?_⟩
    refine Equiv.Ops.fbinVal_reach (H := H) fp op.l {} .double rfl _ _ s (.inr ⟨c, ?_, rfl⟩)
    simp only [fbinCandsP]
    erw [key]
    exact List.mem_eraseDups.2 hc

/-- **The NaN results, exactly, `float`.** -/
theorem fbin_nan32 (op : AOp) (fp : FpCfg) (f g : Bits.binary32)
    (hn : Binary.is_nan 24 128 (op.v32 f g) = true) (s : StG H) :
    eval_fop op.v dtF (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Float (Bits.binop_nan_pl32 f g).1)) ∧
    (∀ o, ∃ c ∈ (LLVM2Lean.IR.FP.nanRes fp.nan .float [toBits32 f, toBits32 g]).cands,
      runMG o (fbinVal fp op.l {} .float (.int 32 (.val (toBits32 f))) (.int 32 (.val (toBits32 g)))) s
        = .ok (.int 32 (.val c))) ∧
    (∀ c ∈ (LLVM2Lean.IR.FP.nanRes fp.nan .float [toBits32 f, toBits32 g]).cands,
      LLVM2Lean.IR.FP.isNaN .float c = true ∧
      ∃ o, runMG o (fbinVal fp op.l {} .float (.int 32 (.val (toBits32 f))) (.int 32 (.val (toBits32 g)))) s
        = .ok (.int 32 (.val c))) ∧
    toBits32 (Bits.binop_nan_pl32 f g).1 ∈
      (LLVM2Lean.IR.FP.nanRes fp.nan .float [toBits32 f, toBits32 g]).cands := by
  have key : LLVM2Lean.IR.fbinCands fp.nan op.l {} .float (toBits32 f) (toBits32 g)
      = (LLVM2Lean.IR.FP.nanRes fp.nan .float [toBits32 f, toBits32 g]).cands.eraseDups := by
    refine (fbinCands_none fp.nan op.l .float (toBits32 f) (toBits32 g)).trans ?_
    erw [FloatRound.bits32 op fp.nan f g]
    simp only [hn, ite_true]
  refine ⟨?_, ?_, ?_, FloatRound.nan32_mem fp.nan f g⟩
  · rw [eval_fop_float, FloatRound.nan32 op f g hn]
  · intro o
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fbinVal_mem (H := H) fp op.l {} .float rfl
      (.val (toBits32 f)) (.val (toBits32 g)) o s
    simp only [fbinCandsP] at hp
    erw [key] at hp
    rcases hp with ⟨he, -⟩ | ⟨c, hc, rfl⟩
    · have := List.mem_eraseDups.2 (LLVM2Lean.IR.FP.Res.dflt_mem
        (LLVM2Lean.IR.FP.nanRes fp.nan .float [toBits32 f, toBits32 g]))
      rw [he] at this; cases this
    · exact ⟨c, List.mem_eraseDups.1 hc, hr⟩
  · intro c hc
    refine ⟨nanRes_isNaN fp.nan .float _ FloatRound.Proofs.pref32 hc, ?_⟩
    refine Equiv.Ops.fbinVal_reach (H := H) fp op.l {} .float rfl _ _ s (.inr ⟨c, ?_, rfl⟩)
    simp only [fbinCandsP]
    erw [key]
    exact List.mem_eraseDups.2 hc

/-- **E3, `double`.** With `nsz` allowed and without `nnan`/`ninf` (D-0034): some oracle gives a
related result, NaN results included. -/
theorem fbin_reach64 (ι : PtrMap) (op : AOp) (fp : FpCfg) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtD v₁ x₁) (h₂ : ValRel ι dtD v₂ x₂) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtD (eval_fop op.v dtD v₁ v₂) (runMG o (fbinVal fp op.l fl .double x₁ x₂) s) := by
  cases h₁ with
  | double f =>
    cases h₂ with
    | double g =>
      have hm : toBits64 (op.v64 f g) ∈ fbinCandsP fp op.l fl .double (.val (toBits64 f)) (.val (toBits64 g)) := by
        simp only [fbinCandsP]
        exact fbinCands_mem fp.nan op.l fl hnnan hninf .double _ _ (v64_mem op fp.nan f g)
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .double rfl _ _ s (.inr ⟨_, hm, rfl⟩)
      refine ⟨o, ?_⟩
      erw [ho]; rw [eval_fop_double]
      exact .val _ _ (.double _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .double rfl
        (.val (toBits64 f)) .poison s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison64 ι)⟩
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | double g =>
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .double rfl
        .poison (.val (toBits64 g)) s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison64 ι)⟩
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .double rfl
        .poison .poison s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison64 ι)⟩

/-- **E3, `float`.** -/
theorem fbin_reach32 (ι : PtrMap) (op : AOp) (fp : FpCfg) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtF v₁ x₁) (h₂ : ValRel ι dtF v₂ x₂) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtF (eval_fop op.v dtF v₁ v₂) (runMG o (fbinVal fp op.l fl .float x₁ x₂) s) := by
  cases h₁ with
  | float f =>
    cases h₂ with
    | float g =>
      have hm : toBits32 (op.v32 f g) ∈ fbinCandsP fp op.l fl .float (.val (toBits32 f)) (.val (toBits32 g)) := by
        simp only [fbinCandsP]
        exact fbinCands_mem fp.nan op.l fl hnnan hninf .float _ _ (v32_mem op fp.nan f g)
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .float rfl _ _ s (.inr ⟨_, hm, rfl⟩)
      refine ⟨o, ?_⟩
      erw [ho]; rw [eval_fop_float]
      exact .val _ _ (.float _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .float rfl
        (.val (toBits32 f)) .poison s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison32 ι)⟩
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | float g =>
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .float rfl
        .poison (.val (toBits32 g)) s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison32 ι)⟩
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      obtain ⟨o, ho⟩ := Equiv.Ops.fbinVal_reach (H := H) fp op.l fl .float rfl
        .poison .poison s (.inl ⟨rfl, rfl⟩)
      exact ⟨o, by erw [ho]; cases op <;> exact .val _ _ (poison32 ι)⟩

/-- **`frem`: no claim.** Vellvm raises an error on `frem` of two `double`s / `float`s. -/
theorem frem_noclaim64 (f g : Bits.binary64) :
    ∃ e, eval_fop .FRem dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
      = .raise_error e := ⟨_, rfl⟩

theorem frem_noclaim32 (f g : Bits.binary32) :
    ∃ e, eval_fop .FRem dtF (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
      = .raise_error e := ⟨_, rfl⟩

/-! ## `fneg` -/

/-- **E1, `double`**, every value (NaNs included), every oracle, no fast-math flag. -/
theorem fneg_agree64 (ι : PtrMap) (fp : FpCfg) (v : dvalue) (x : Val) (h : ValRel ι dtD v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtD (eval_fneg dtD v) (runMG o (fnegVal fp {} .double x) s) := by
  cases h with
  | double f =>
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fnegVal_mem (H := H) fp {} .double rfl (.val (toBits64 f)) o s
    erw [hr]
    simp only [Equiv.Ops.fnegCandsP] at hp
    erw [fnegCands_none] at hp
    rw [pickRes_single hp]
    have e : LLVM2Lean.IR.FP.fneg (toBits64 f) = toBits64 (Floats.Float.neg f) := by
      rw [Float.toBits64_neg]
    erw [e]
    exact .val _ _ (.double _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fnegVal_mem (H := H) fp {} .double rfl .poison o s
    erw [hr]; rw [pickRes_nil hp]
    exact .val _ _ (poison64 ι)

theorem fneg_agree32 (ι : PtrMap) (fp : FpCfg) (v : dvalue) (x : Val) (h : ValRel ι dtF v x)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtF (eval_fneg dtF v) (runMG o (fnegVal fp {} .float x) s) := by
  cases h with
  | float f =>
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fnegVal_mem (H := H) fp {} .float rfl (.val (toBits32 f)) o s
    erw [hr]
    simp only [Equiv.Ops.fnegCandsP] at hp
    erw [fnegCands_none] at hp
    rw [pickRes_single hp]
    have e : LLVM2Lean.IR.FP.fneg (toBits32 f) = toBits32 (Floats.Float32.neg f) := by
      rw [Float.toBits32_neg]
    erw [e]
    exact .val _ _ (.float _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.fnegVal_mem (H := H) fp {} .float rfl .poison o s
    erw [hr]; rw [pickRes_nil hp]
    exact .val _ _ (poison32 ι)

/-- **E3, `double`**, with `nsz` allowed, without `nnan`/`ninf` (D-0034). -/
theorem fneg_reach64 (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (v : dvalue) (x : Val) (h : ValRel ι dtD v x) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtD (eval_fneg dtD v) (runMG o (fnegVal fp fl .double x) s) := by
  cases h with
  | double f =>
    obtain ⟨o, ho⟩ := Equiv.Ops.fnegVal_reach (H := H) fp fl .double rfl (.val (toBits64 f)) s
      (.inr ⟨_, fnegCands_mem fl hnnan hninf .double _, rfl⟩)
    refine ⟨o, ?_⟩
    have e : LLVM2Lean.IR.FP.fneg (toBits64 f) = toBits64 (Floats.Float.neg f) := by
      rw [Float.toBits64_neg]
    erw [ho, e]
    exact .val _ _ (.double _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨o, ho⟩ := Equiv.Ops.fnegVal_reach (H := H) fp fl .double rfl .poison s (.inl ⟨rfl, rfl⟩)
    exact ⟨o, by erw [ho]; exact .val _ _ (poison64 ι)⟩

theorem fneg_reach32 (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (v : dvalue) (x : Val) (h : ValRel ι dtF v x) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtF (eval_fneg dtF v) (runMG o (fnegVal fp fl .float x) s) := by
  cases h with
  | float f =>
    obtain ⟨o, ho⟩ := Equiv.Ops.fnegVal_reach (H := H) fp fl .float rfl (.val (toBits32 f)) s
      (.inr ⟨_, fnegCands_mem fl hnnan hninf .float _, rfl⟩)
    refine ⟨o, ?_⟩
    have e : LLVM2Lean.IR.FP.fneg (toBits32 f) = toBits32 (Floats.Float32.neg f) := by
      rw [Float.toBits32_neg]
    erw [ho, e]
    exact .val _ _ (.float _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨o, ho⟩ := Equiv.Ops.fnegVal_reach (H := H) fp fl .float rfl .poison s (.inl ⟨rfl, rfl⟩)
    exact ⟨o, by erw [ho]; exact .val _ _ (poison32 ι)⟩

/-! ## `fcmp` -/

/-- **E1, `double`**: all 16 predicates, every value (NaNs included), every oracle; `nsz` allowed,
`nnan`/`ninf` excluded (D-0034). The result is an `i1`. -/
theorem fcmp_agree64 (ι : PtrMap) (c : Vellvm.Syntax.LLVMAst.fcmp) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtD v₁ x₁) (h₂ : ValRel ι dtD v₂ x₂) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtI1 (eval_fcmp c dtD v₁ v₂) (runMG o (fcmpVal (cmpPred c) fl .double x₁ x₂) s) := by
  cases h₁ with
  | double f =>
    cases h₂ with
    | double g =>
      erw [fcmpVal_run (H := H) (cmpPred c) fl .double rfl (.val (toBits64 f)) (.val (toBits64 g)) o s]
      simp only [eval_fcmp, Vellvm.Semantics.DynamicValues.eval_fcmp_base, fcmpRes, hnnan, hninf,
        Bool.false_and, Bool.or_false]
      rw [double_cmp_eq]
      rw [show toBits64 f = toBits64 f from rfl,
        show toBits64 g = toBits64 g from rfl]
      exact .val _ _ (valRel_i1 ι _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcmpVal_run (H := H) _ fl .double rfl (.val (toBits64 f)) .poison o s]
      exact .val _ _ (valRel_i1_poison ι)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | double g =>
      erw [fcmpVal_run (H := H) _ fl .double rfl .poison (.val (toBits64 g)) o s]
      exact .val _ _ (valRel_i1_poison ι)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcmpVal_run (H := H) _ fl .double rfl .poison .poison o s]
      exact .val _ _ (valRel_i1_poison ι)

theorem fcmp_agree32 (ι : PtrMap) (c : Vellvm.Syntax.LLVMAst.fcmp) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtF v₁ x₁) (h₂ : ValRel ι dtF v₂ x₂) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtI1 (eval_fcmp c dtF v₁ v₂) (runMG o (fcmpVal (cmpPred c) fl .float x₁ x₂) s) := by
  cases h₁ with
  | float f =>
    cases h₂ with
    | float g =>
      erw [fcmpVal_run (H := H) (cmpPred c) fl .float rfl (.val (toBits32 f)) (.val (toBits32 g)) o s]
      simp only [eval_fcmp, Vellvm.Semantics.DynamicValues.eval_fcmp_base, fcmpRes, hnnan, hninf,
        Bool.false_and, Bool.or_false]
      rw [float_cmp_eq]
      rw [show toBits32 f = toBits32 f from rfl,
        show toBits32 g = toBits32 g from rfl]
      exact .val _ _ (valRel_i1 ι _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcmpVal_run (H := H) _ fl .float rfl (.val (toBits32 f)) .poison o s]
      exact .val _ _ (valRel_i1_poison ι)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h₂ with
    | float g =>
      erw [fcmpVal_run (H := H) _ fl .float rfl .poison (.val (toBits32 g)) o s]
      exact .val _ _ (valRel_i1_poison ι)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcmpVal_run (H := H) _ fl .float rfl .poison .poison o s]
      exact .val _ _ (valRel_i1_poison ι)

end Ops

/-! ## Contractions

`Inst.exec` runs `fbinCVal fp op fl f contr ρ` (`LLVM2Lean/IR/Sem/Float.lean:405`). With no
contraction it is `fbinVal` (`fbinCVal_nil`, `rfl`): the statements above. With some, it computes
each contraction's candidates (`Contraction.cands`: reads its operands and guard in `ρ`) and then
either returns the instruction's own result (`pick fp own`, `own = fbinCands …`) without a choice, or
`FVM.either`s between a fused result and its own. Vellvm never fuses (it ignores `contract`). So:

* `fbinCVal_reach_own`: whatever `fbinVal` gives at some oracle, `fbinCVal` gives at some oracle,
  provided the contraction lists are computed without depending on the oracle (`OracleFree`:
  same value and state at every oracle; true when the operands are locals or constants, as
  `cands_plain` shows for plain local operands);
* `fbinC_reach64/32` (**E3**): Vellvm's result is one of LLVM2Lean's results with contractions.

E1 does **not** hold with a contraction: at the oracles taking the fused branch, LLVM2Lean may
return `fma(a, b, c)` rounded once, which Vellvm never computes. That is a difference, **D-0040**
(both-allowed, LLVM2Lean allows more); it is not hidden here. A contraction refused by the
front end (`Contraction.refused`) whose guard holds is `unsupported` (no claim), which falls outside
`OracleFree`'s successful run, so no statement here covers it. -/

section Contractions
open LLVM2Lean.IR (HeapView Who decCand pick fbinCands fbinCVal Contraction FmaOpd Opd Env NanDefault
  contrCands FBinOp)
open Equiv.Ops (pickIdx runMG_pick_bind runMG_pick_reach runMG_pick decCand_pickRes fbinVal_run runMG_pure)
variable {H : Type} [LHeap H] {α β : Type}

theorem runMG_bind_of_run (o : FVM.Orc) (m : MG H α) (k : α → MG H β) (s s₁ : StG H)
    (l : List LLVM2Lean.IR.Event) (a : α) (h : m.run o s = .ret l (.ok a, s₁)) :
    runMG o (m >>= k) s = runMG o (k a) s₁ := by
  unfold runMG
  rw [FVM.SemM.run_bind, h]
  simp only [FVM.T.ret_bind]
  cases (k a).run o s₁ with
  | ret l' r => rfl
  | div d => rfl

/-- A computation that succeeds with the same value and final state at every oracle (it reads no
oracle that matters). -/
def OracleFree (m : MG H α) (s : StG H) (a : α) (s₁ : StG H) : Prop :=
  ∀ o, ∃ l, m.run o s = .ret l (.ok a, s₁)

theorem runMG_retInt_pick (fp : FpCfg) {w : Nat} (cs : List (BitVec w)) (o : FVM.Orc) (s : StG H) :
    runMG o (do return Val.int w (← pick fp cs) : MG H Val) s
      = .ok (.int w (decCand cs (pickIdx fp cs o s))) := by
  rw [runMG_pick_bind]; rfl

omit [LHeap H] in
theorem chooseBool_run [HeapView H] (o : FVM.Orc) (s : StG H) :
    FVM.SemM.run (FVM.chooseBool .int : MG H Bool) o s
      = .ret [] (.ok (FVM.decBool (o.int (FVM.HasTicks.tick s .int))), FVM.HasTicks.bump s .int) := rfl


variable [Who] in
theorem fbinCVal_cons_eq (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (c : Contraction) (cs : List Contraction) (ρ : Env) (x y : PVal f.width) :
    (fbinCVal fp op fl f (c :: cs) ρ (.int f.width x) (.int f.width y) : MG H Val)
      = ((c :: cs).mapM (·.cands fp.nan f ρ (fbinCandsP fp op fl f x y)) >>= fun fused =>
          if fp.reads == .several && fused.all (· == fbinCandsP fp op fl f x y) then
            (do return .int f.width (← pick fp (fbinCandsP fp op fl f x y)))
          else FVM.either .int (do return .int f.width (← pick fp (← LLVM2Lean.IR.pickAlt fused)))
            (do return .int f.width (← pick fp (fbinCandsP fp op fl f x y)))) := by
  have hf' : (!f.arith) = false := by simp [hf]
  simp only [fbinCVal, hf', Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind]
  rfl

variable [Who] in
/-- **With contractions, the instruction's own results stay reachable**: when the contractions'
candidate lists are computed without reading the oracle (`OracleFree`), every result `fbinVal`
gives at some oracle, `fbinCVal` gives at some oracle (`either`'s own branch). -/
theorem fbinCVal_reach_own (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (c : Contraction) (cs : List Contraction) (ρ : Env) (x y : PVal f.width) (s s₁ : StG H)
    (fused : List (List (BitVec f.width)))
    (hm : OracleFree ((c :: cs).mapM (·.cands fp.nan f ρ (fbinCandsP fp op fl f x y))) s fused s₁)
    (o : FVM.Orc) :
    ∃ o', runMG o' (fbinCVal fp op fl f (c :: cs) ρ (.int f.width x) (.int f.width y)) s
      = runMG o (fbinVal fp op fl f (.int f.width x) (.int f.width y)) s := by
  rw [fbinVal_run fp op fl f hf, map_eq_pure_bind, runMG_pick_bind, runMG_pure]
  generalize hcs : fbinCandsP fp op fl f x y = own at hm
  have hp := decCand_pickRes own (pickIdx fp own o s)
  generalize decCand own (pickIdx fp own o s) = p at hp
  have key : ∀ o', runMG o' (fbinCVal fp op fl f (c :: cs) ρ (.int f.width x) (.int f.width y)) s
      = runMG o' (if fp.reads == .several && fused.all (· == own) then
            (do return Val.int f.width (← pick fp own))
          else FVM.either .int (do return .int f.width (← pick fp (← LLVM2Lean.IR.pickAlt fused)))
            (do return .int f.width (← pick fp own))) s₁ := by
    intro o'
    obtain ⟨l, hl⟩ := hm o'
    rw [fbinCVal_cons_eq fp op fl f hf, hcs]
    exact runMG_bind_of_run o' _ _ s s₁ l fused hl
  split at key
  · obtain ⟨o₂, h₂⟩ := runMG_pick_reach (H := H) fp own s₁ hp
    refine ⟨o₂, ?_⟩
    rw [key, runMG_retInt_pick]; rw [runMG_pick] at h₂; cases h₂; rfl
  · obtain ⟨o₂, h₂⟩ := runMG_pick_reach (H := H) fp own (FVM.HasTicks.bump s₁ .int) hp
    rw [runMG_pick] at h₂; cases h₂
    let t := FVM.HasTicks.tick s₁ .int
    refine ⟨⟨fun n => if n = t then 0 else o₂.int n, o₂.env⟩, ?_⟩
    rw [key]
    unfold FVM.either
    rw [runMG_bind_of_run _ _ _ s₁ _ [] _ (chooseBool_run _ s₁)]
    simp only [t, ite_true]
    show runMG _ (do return Val.int f.width (← pick fp own)) _ = _
    rw [runMG_retInt_pick]
    congr 3
    simp only [pickIdx]
    split
    · simp [FVM.HasTicks.tick_bump_self]
    · rfl

/-- A plain operand: a local of the instruction's format, not widened. -/
def FmaOpd.Plain (f : FTy) (ρ : Env) (o : FmaOpd) (x : BitVec f.width) : Prop :=
  o.src = none ∧ ∃ l, o.o = .loc l ∧ ρ[l]? = some (.int f.width (.val x))

variable [Who] in
theorem FmaOpd.read_plain (nd : NanDefault) (f : FTy) (ρ : Env) (o : FmaOpd) (x : BitVec f.width)
    (h : FmaOpd.Plain f ρ o x) :
    (o.read nd f ρ : MG H _) = pure (some (if o.neg then [x].map LLVM2Lean.IR.FP.fneg else [x])) := by
  obtain ⟨hs, l, hl, hρ⟩ := h
  simp [FmaOpd.read, hs, hl, LLVM2Lean.IR.Opd.eval, hρ, Option.map]

variable [Who] in
theorem cands_plain (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width)) (c : Contraction)
    (hr : c.refused = false) (hg : c.guard = none) (x y z : BitVec f.width)
    (ha : FmaOpd.Plain f ρ c.a x) (hb : FmaOpd.Plain f ρ c.b y) (hc : FmaOpd.Plain f ρ c.c z) :
    (c.cands nd f ρ own : MG H _) = pure (contrCands nd c.fl f
      (if c.a.neg then [x].map LLVM2Lean.IR.FP.fneg else [x])
      (if c.b.neg then [y].map LLVM2Lean.IR.FP.fneg else [y])
      (if c.c.neg then [z].map LLVM2Lean.IR.FP.fneg else [z])) := by
  simp only [Contraction.cands, hr, Contraction.holds, hg, Bool.false_eq_true, ite_false]
  rw [FmaOpd.read_plain nd f ρ _ _ ha, FmaOpd.read_plain nd f ρ _ _ hb, FmaOpd.read_plain nd f ρ _ _ hc]
  simp

variable [Who] in
/-- The `OracleFree` hypothesis is met by a single unguarded contraction on plain local operands
(the `fmul`+`fadd contract` shape): its candidates are computed without an oracle read. -/
theorem oracleFree_plain (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width))
    (c : Contraction) (hr : c.refused = false) (hg : c.guard = none) (x y z : BitVec f.width)
    (ha : FmaOpd.Plain f ρ c.a x) (hb : FmaOpd.Plain f ρ c.b y) (hc : FmaOpd.Plain f ρ c.c z)
    (s : StG H) :
    OracleFree ([c].mapM (·.cands nd f ρ own)) s [contrCands nd c.fl f
      (if c.a.neg then [x].map LLVM2Lean.IR.FP.fneg else [x])
      (if c.b.neg then [y].map LLVM2Lean.IR.FP.fneg else [y])
      (if c.c.neg then [z].map LLVM2Lean.IR.FP.fneg else [z])] s := by
  intro o
  refine ⟨[], ?_⟩
  simp only [List.mapM_cons, List.mapM_nil]
  rw [cands_plain nd f ρ own c hr hg x y z ha hb hc]
  rfl

theorem valRel_double_int {ι : PtrMap} {v : dvalue} {x : Val} (h : ValRel ι dtD v x) :
    ∃ p, x = .int 64 p := by
  cases h with
  | double f => exact ⟨_, rfl⟩
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht; exact ⟨_, rfl⟩

theorem valRel_float_int {ι : PtrMap} {v : dvalue} {x : Val} (h : ValRel ι dtF v x) :
    ∃ p, x = .int 32 p := by
  cases h with
  | float f => exact ⟨_, rfl⟩
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht; exact ⟨_, rfl⟩


variable [Who] in
/-- **E3 with contractions, `double`**: with a nonempty contraction list whose candidate lists do
not depend on the oracle, some oracle gives Vellvm's result (`either`'s own branch). Not E1: the
fused branch is **D-0040**. `OracleFree` is discharged by `oracleFree_plain` for one unguarded
contraction on plain local operands only; guarded (phi/select) contractions and `fpext`-widened
operands are not covered here. -/
theorem fbinC_reach64 (ι : PtrMap) (op : AOp) (fp : FpCfg) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtD v₁ x₁) (h₂ : ValRel ι dtD v₂ x₂) (c : Contraction) (cs : List Contraction)
    (ρ : Env) (s : StG H)
    (hm : ∀ p₁ p₂, x₁ = .int 64 p₁ → x₂ = .int 64 p₂ → ∃ fused s₁,
      OracleFree ((c :: cs).mapM (·.cands fp.nan .double ρ (fbinCandsP fp op.l fl .double p₁ p₂)))
        s fused s₁) :
    ∃ o, ResultRel.Strict ι dtD (eval_fop op.v dtD v₁ v₂)
      (runMG o (fbinCVal fp op.l fl .double (c :: cs) ρ x₁ x₂) s) := by
  obtain ⟨o, ho⟩ := fbin_reach64 (H := H) ι op fp fl hnnan hninf v₁ v₂ x₁ x₂ h₁ h₂ s
  obtain ⟨p₁, rfl⟩ := valRel_double_int h₁
  obtain ⟨p₂, rfl⟩ := valRel_double_int h₂
  obtain ⟨fused, s₁, hf⟩ := hm p₁ p₂ rfl rfl
  obtain ⟨o', ho'⟩ := fbinCVal_reach_own (H := H) fp op.l fl .double rfl c cs ρ p₁ p₂ s s₁
    fused hf o
  exact ⟨o', by erw [ho']; exact ho⟩

variable [Who] in
/-- **E3 with contractions, `float`.** -/
theorem fbinC_reach32 (ι : PtrMap) (op : AOp) (fp : FpCfg) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v₁ v₂ : dvalue) (x₁ x₂ : Val)
    (h₁ : ValRel ι dtF v₁ x₁) (h₂ : ValRel ι dtF v₂ x₂) (c : Contraction) (cs : List Contraction)
    (ρ : Env) (s : StG H)
    (hm : ∀ p₁ p₂, x₁ = .int 32 p₁ → x₂ = .int 32 p₂ → ∃ fused s₁,
      OracleFree ((c :: cs).mapM (·.cands fp.nan .float ρ (fbinCandsP fp op.l fl .float p₁ p₂)))
        s fused s₁) :
    ∃ o, ResultRel.Strict ι dtF (eval_fop op.v dtF v₁ v₂)
      (runMG o (fbinCVal fp op.l fl .float (c :: cs) ρ x₁ x₂) s) := by
  obtain ⟨o, ho⟩ := fbin_reach32 (H := H) ι op fp fl hnnan hninf v₁ v₂ x₁ x₂ h₁ h₂ s
  obtain ⟨p₁, rfl⟩ := valRel_float_int h₁
  obtain ⟨p₂, rfl⟩ := valRel_float_int h₂
  obtain ⟨fused, s₁, hf⟩ := hm p₁ p₂ rfl rfl
  obtain ⟨o', ho'⟩ := fbinCVal_reach_own (H := H) fp op.l fl .float rfl c cs ρ p₁ p₂ s s₁
    fused hf o
  exact ⟨o', by erw [ho']; exact ho⟩

end Contractions

/-! ## Non-vacuity (corpus) and mutations (rule 6) -/

section Examples
open LLVM2Lean.IR (Env Contraction fbinCVal)
variable {H : Type} [LHeap H]

/-- `tests/llvm-arith/float/float_fdiv.ll`: `fdiv float 1.0, 1024.0`, E1 at every oracle. -/
example (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtF
      (eval_fop .FDiv dtF (.DVALUE_Base (.DVALUE_Float (ofBits32 0x3F800000#32)))
        (.DVALUE_Base (.DVALUE_Float (ofBits32 0x44800000#32))))
      (runMG o (fbinVal {} .fdiv {} .float (.int 32 (.val (toBits32 (ofBits32 0x3F800000#32))))
        (.int 32 (.val (toBits32 (ofBits32 0x44800000#32))))) s) :=
  fbin_agree32 PtrMap.empty .div {} _ _ _ _ (.float _) (.float _) (by rintro ⟨f, g, h1, h2, h3⟩; cases h1; cases h2; revert h3; decide) o s

/-- `tests/llvm-arith/double/snan.ll` (D-0011): `fadd double sNaN(1), 3.14`. Vellvm keeps the
signalling NaN `0x7FF0000000000001`; it is one of LLVM2Lean's results (E3). -/
example (s : StG H) :
    ∃ o, ResultRel.Strict PtrMap.empty dtD
      (eval_fop .FAdd dtD (.DVALUE_Base (.DVALUE_Double (ofBits64 0x7FF0000000000001#64)))
        (.DVALUE_Base (.DVALUE_Double (ofBits64 0x40091EB851EB851F#64))))
      (runMG o (fbinVal {} .fadd {} .double (.int 64 (.val (toBits64 (ofBits64 0x7FF0000000000001#64))))
        (.int 64 (.val (toBits64 (ofBits64 0x40091EB851EB851F#64))))) s) :=
  fbin_reach64 PtrMap.empty .add {} {} rfl rfl _ _ _ _ (.double _) (.double _) s

/-- Mutation (opcode): `fsub` instead of `fdiv` on `float_fdiv.ll`'s operands: Vellvm's `fdiv` result
`0x3A800000` is not LLVM2Lean's `fsub` result. -/
example : LLVM2Lean.IR.FBinOp.bits .fsub .preferred .float 0x3F800000#32 0x44800000#32 ≠
    .bits 0x3A800000#32 := by decide

/-! Reviewer G3. `fcmp` with a NaN operand (`tests/llvm-arith/double/fcmp.ll` shape: `fcmp uno/une/oeq
double NaN, 1.0`): `uno`, `une` true and `oeq` false on both sides; mutation: `ord` for `uno`. -/
example : double_cmp .FUno (ofBits64 0x7FF8000000000000#64) (ofBits64 0x3FF0000000000000#64)
    = dvalue_base.DVALUE_I 1 (Integers.one 1) := by
  rw [double_cmp_eq, Float.toBits64_ofBits64, Float.toBits64_ofBits64]; rfl
example : (cmpPred .FUno).bits .double 0x7FF8000000000000#64 0x3FF0000000000000#64 = true ∧
    (cmpPred .FUne).bits .double 0x7FF8000000000000#64 0x3FF0000000000000#64 = true ∧
    (cmpPred .FOeq).bits .double 0x7FF8000000000000#64 0x3FF0000000000000#64 = false := by decide
/-- Mutation (predicate): `ord` in place of `uno` gives the other answer. -/
example : (cmpPred .FOrd).bits .double 0x7FF8000000000000#64 0x3FF0000000000000#64 ≠
    (cmpPred .FUno).bits .double 0x7FF8000000000000#64 0x3FF0000000000000#64 := by decide

/-- `fneg` of the signalling NaN `0x7FF0000000000001`: both sides flip the sign only. -/
example : toBits64 (Floats.Float.neg (ofBits64 0x7FF0000000000001#64)) = 0xFFF0000000000001#64 ∧
    LLVM2Lean.IR.FP.fneg (0x7FF0000000000001#64) = 0xFFF0000000000001#64 := by
  rw [Float.toBits64_neg, Float.toBits64_ofBits64]; exact ⟨by decide, by decide⟩
/-- Mutation (payload): the quieted NaN is not `fneg`'s result. -/
example : LLVM2Lean.IR.FP.fneg (0x7FF0000000000001#64) ≠ 0xFFF8000000000001#64 := by decide

/-- `nsz` (`fbin_reach64`): `fadd nsz double -0.0, -0.0` has both zeros as candidates; Vellvm's
`-0.0` is one of them (the other oracle gives `+0.0`, which Vellvm never returns). -/
example : (LLVM2Lean.IR.fbinCands .preferred .fadd {nsz := true} .double 0x8000000000000000#64
      0x8000000000000000#64 == [0x8000000000000000#64, 0#64]) = true ∧
    toBits64 (AOp.v64 .add (ofBits64 0x8000000000000000#64) (ofBits64 0x8000000000000000#64))
      = 0x8000000000000000#64 := ⟨by decide, by decide⟩

/-- E1's NaN hypothesis is needed: on `snan.ll`'s `fadd double sNaN(1), 3.14`, the zero oracle gives
the preferred NaN and another oracle the unquieted operand (Vellvm's result): the result depends on
the oracle. -/
example (s : StG H) :
    runMG FVM.Orc.zero (fbinVal {} .fadd {} .double (.int 64 (.val 0x7FF0000000000001#64))
        (.int 64 (.val 0x40091EB851EB851F#64))) s = .ok (.int 64 (.val 0x7FF8000000000000#64)) ∧
    runMG ⟨fun _ => 4, fun _ => 0⟩ (fbinVal {} .fadd {} .double (.int 64 (.val 0x7FF0000000000001#64))
        (.int 64 (.val 0x40091EB851EB851F#64))) s = .ok (.int 64 (.val 0x7FF0000000000001#64)) := by
  have hc : LLVM2Lean.IR.fbinCands .preferred .fadd {} .double 0x7FF0000000000001#64 0x40091EB851EB851F#64
      = [0x7FF8000000000000#64, 0xFFF8000000000000#64, 0x7FF8000000000001#64, 0xFFF8000000000001#64,
         0x7FF0000000000001#64, 0xFFF0000000000001#64] := by
    apply eq_of_beq; decide
  constructor <;>
  · erw [Equiv.Ops.fbinVal_run (H := H) {} .fadd {} .double rfl, Equiv.Ops.runMG_map_pick]
    simp only [Equiv.Ops.fbinCandsP]
    erw [hc]
    rfl

/-- Reviewer G1, non-vacuity: `%m = fmul contract double %a, %b; %r = fadd contract double %m, %c`
(`fadd` with the contraction `fma(a, b, c)`, plain local operands). Some oracle gives Vellvm's
unfused `fadd` result. -/
example (s : StG H) [LLVM2Lean.IR.Who] (a b c d : Bits.binary64) :
    let ρ : Env := #[.int 64 (.val (toBits64 a)), .int 64 (.val (toBits64 b)), .int 64 (.val (toBits64 c))]
    let k : Contraction := { a := { o := .loc 0 }, b := { o := .loc 1 }, c := { o := .loc 2 } }
    ∃ o, ResultRel.Strict PtrMap.empty dtD
      (eval_fop .FAdd dtD (.DVALUE_Base (.DVALUE_Double d)) (.DVALUE_Base (.DVALUE_Double c)))
      (runMG o (fbinCVal {} .fadd {} .double [k] ρ
        (.int 64 (.val (toBits64 d))) (.int 64 (.val (toBits64 c)))) s) := by
  intro ρ k
  refine fbinC_reach64 PtrMap.empty .add {} {} rfl rfl _ _ _ _ (.double _) (.double _) k [] ρ s ?_
  intro p₁ p₂ _ _
  exact ⟨_, _, oracleFree_plain _ .double ρ _ k rfl rfl (toBits64 a) (toBits64 b) (toBits64 c)
    ⟨rfl, 0, rfl, rfl⟩ ⟨rfl, 1, rfl, rfl⟩ ⟨rfl, 2, rfl, rfl⟩ s⟩

end Examples

end Equiv.Ops.FOps
