import Equiv.Sim.InstrF4Mem
import Equiv.Corr.FragmentF5

/-!
# F5's operands: `atomVal5` and `opd_sim5` (statements)

F4's operand lemma (`RelF4.opd_sim4`) takes `tatomD4` (F3's register types, F4's atoms), and its
Vellvm evaluator `LocalsLive4.atomVal4` is `InstrF2.atomVal2` plus `null` and `@g`. Neither has a
floating-point literal: `VInstr.atomVal` has no `EXP_Float` arm, and `atomVal2L` evaluates the
fields of an aggregate literal with `atomVal2` (so no `float` literal, `null` or `@g` inside one).
F5's atoms (`Corr.atomD5`, `FragmentX.atomX 5`) add decimal and `0x` literals at `float`/`double`
(`ConstRel.fp`: LLVM2Lean's `.cast .bitcast {} (.int w) (.fp f) (.int w k)`, `k` the bits of
Vellvm's parse `fpLit?`), also as fields of aggregate literals (`atomD5L` with `tyD5` fields).
This file states:

* `atomVal5 l genv t e`: Vellvm's value of an F5 atom, by its own mutual recursion with the
  aggregate fields (`atomVal5L`): `EXP_Float` by `denote_float_syntax_as_float` (`Denotation.lean:184`,
  as `denote_exp`, `:245-248`), `@g` from the global environment (as `atomVal4`), struct, array,
  vector and `c"…"` literals by `canonicalize_agg` of the fields' `atomVal5L` (as `atomVal2`), and
  every other atom by `InstrF3.atomVal3` (locals, integer and boolean literals, `undef`, `poison`,
  `zeroinitializer` through `default_dvalue_of_dtyp`, which gives `+0.0` at `float`/`double`, and
  `null`).
* `atomVal5_of_atomVal4`: `atomVal5` extends `atomVal4` (so F4's address operands keep their value).
* `VRun_atom5`/`VRun_atom5L`: Vellvm's run of `denote_exp'` of an F5 atom is its `atomVal5`
  (`InstrF2.VRun_atom2'`, `InstrF4Mem.VRun_atom4`), for every `Runner`.
* `opd_sim5`: `opd_sim4` at F5's typed atoms (`tatomD5`): the two values are `ValRel`-related, every
  Vellvm pointer leaf is `LivePtr4`, and LLVM2Lean's value has no provenance-free pointer. The
  LLVM2Lean side is `EvalsTo` (an `@g` reads the address table).
* `opd_sim5_pf`: the pointer-free case (`ptrFreeD dt`: integers, `float`/`double`, and aggregates and
  integer vectors of them), at every heap type `H` and pointer map `ι`, with LLVM2Lean's operand
  `pure` (`Opd.eval ρ oc = pure w`) and no `LocalsLive4`/`GlobalsLive4` premise: the shape the float
  operation step consumes, for operands of `fadd`…`fcmp`, the conversions and the
  stored value of a `store`.

Duplication: `atomVal5` restates `atomVal2`'s aggregate arms (its fields need the new atoms), and the
opens are `InstrF4Mem`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 LivePtr4)
open Equiv.Sim.InstrF4Mem (EvalsTo GlobalOpd)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap)
open LLVM2Lean.IR (Env Ctx Val Module M MG St LHeap Who)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.OpdF5

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm's value of an F5 atom -/

mutual
/-- **The value of an F5 atom** (`Corr.atomD5`) at type `t`, in the locals `l` and the global
environment `genv` (module docstring). -/
def atomVal5 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    Option dtyp → exp dtyp → Option dvalue
  | _, EXP_Struct es => (atomVal5L l genv es).map
      (fun vs => canonicalize_agg (DTYPE_Struct false (es.map Prod.fst)) vs)
  | _, EXP_Array es =>
      (atomVal5L l genv es).map (fun vs => canonicalize_agg (array_typ_of_texps false es) vs)
  | _, EXP_Vector es =>
      (atomVal5L l genv es).map (fun vs => canonicalize_agg (array_typ_of_texps true es) vs)
  | _, EXP_Cstring es => (atomVal5L l genv es).map (fun vs => DVALUE_Array false vs)
  | some dt, EXP_Float f =>
      match denote_float_syntax_as_float dt f with
      | raise_ret v => some v
      | _ => none
  | _, EXP_Ident (ID_Global g) => Maps.lookup g genv
  | t, e => atomVal3 l t e
/-- `atomVal5` on typed atoms, in order. -/
def atomVal5L (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    List (dtyp × exp dtyp) → Option (List dvalue)
  | [] => some []
  | (t, e) :: r =>
      match atomVal5 l genv (some t) e, atomVal5L l genv r with
      | some v, some vs => some (v :: vs)
      | _, _ => none
end

open Equiv.Sim.InstrF2 (atomVal2 atomVal2L) in
mutual
/-- `atomVal5` extends `InstrF2.atomVal2`. -/
theorem atomVal5_of_atomVal2 {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    (t : Option dtyp) → (e : exp dtyp) → (v : dvalue) → atomVal2 l t e = some v →
      atomVal5 l genv t e = some v
  | t, e, v, h => by
      cases e
      case EXP_Struct es =>
        rw [atomVal2.eq_1, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [atomVal5.eq_1, atomVal5L_of_atomVal2L es vs hvs]; rfl
      case EXP_Array es =>
        rw [atomVal2.eq_2, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [atomVal5.eq_2, atomVal5L_of_atomVal2L es vs hvs]; rfl
      case EXP_Vector es =>
        rw [atomVal2.eq_3, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [atomVal5.eq_3, atomVal5L_of_atomVal2L es vs hvs]; rfl
      case EXP_Cstring es =>
        rw [atomVal2.eq_4, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [atomVal5.eq_4, atomVal5L_of_atomVal2L es vs hvs]; rfl
      case EXP_Ident i =>
        cases i <;> cases t <;> simp_all [atomVal5, atomVal3, atomVal2, atomVal]
      all_goals (cases t <;> simp_all [atomVal5, atomVal3, atomVal2, atomVal])
/-- `atomVal5_of_atomVal2` on typed atoms. -/
theorem atomVal5L_of_atomVal2L {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    (es : List (dtyp × exp dtyp)) → (vs : List dvalue) → atomVal2L l es = some vs →
      atomVal5L l genv es = some vs
  | [], vs, h => by simpa [atomVal2L, atomVal5L] using h
  | (t, e) :: r, vs, h => by
      rw [atomVal2L] at h
      split at h
      · rename_i v vs' hv hvs
        cases h
        rw [atomVal5L, atomVal5_of_atomVal2 (some t) e v hv, atomVal5L_of_atomVal2L r vs' hvs]
      · cases h
end

/-- `atomVal5` extends F4's `atomVal4`: where `atomVal4` has a value, `atomVal5` has the same. -/
theorem atomVal5_of_atomVal4 {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {t : Option dtyp} {e : exp dtyp} {v : dvalue}
    (h : Equiv.Sim.LocalsLive4.atomVal4 l genv t e = some v) : atomVal5 l genv t e = some v := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      cases t <;> simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal5] using h
    case ID_Local x => exact atomVal5_of_atomVal2 t _ v h
  case EXP_Null =>
    cases t <;> simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, atomVal5] using h
  all_goals exact atomVal5_of_atomVal2 t _ v h

/-! ## Vellvm's run -/

/-- `denote_exp'` of a floating-point literal at a type is its `denote_float_syntax_as_float`. -/
theorem denote_exp'_float (dt : dtyp) (f : float_syntax) :
    denote_exp' (some dt) (EXP_Float f) = EOU_to_itree (denote_float_syntax_as_float dt f) := by
  simp only [denote_exp', denote_exp]; exact withCall_EOU _

mutual
/-- **An F5 atom runs to its value** (`atomVal5`), for every `Runner`. -/
theorem VRun_atom5 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp)
    (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomVal5 (locals s) (globals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  cases e with
  | EXP_Struct es =>
    rw [atomVal5.eq_1, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_struct, bind_bind]
    refine (VRun_atom5L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Array es =>
    rw [atomVal5.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_array, bind_bind]
    refine (VRun_atom5L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Vector es =>
    rw [atomVal5.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_vector, bind_bind]
    refine (VRun_atom5L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Cstring es =>
    rw [atomVal5.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_cstring, bind_bind]
    refine (VRun_atom5L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Float f =>
    cases t with
    | none => simp [atomVal5, atomVal3, InstrF2.atomVal2, atomVal] at h
    | some dt =>
      rw [atomVal5.eq_5] at h
      rw [denote_exp'_float]
      split at h
      · rename_i w hw; cases h; rw [hw, VRun_EOU_ret]; exact .refl _
      all_goals cases h
  | EXP_Ident i =>
    cases i
    case ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
      simp only [bind_ret_l]
      exact r.gread g k s v (by cases t <;> simpa [atomVal5] using h)
    case ID_Local x =>
      exact VRun_atom3 r t _ k s v (by cases t <;> simpa [atomVal5, atomVal3] using h)
  | _ =>
    refine VRun_atom3 r t _ k s v ?_
    cases t <;> simpa [atomVal5] using h
/-- `VRun_atom5` on the fields of an aggregate literal. -/
theorem VRun_atom5L {R O : Type} (r : Runner R O) (es : List (dtyp × exp dtyp))
    (k : List dvalue → CFGtop R) (s : FusedS) (vs : List dvalue)
    (h : atomVal5L (locals s) (globals s) es = some vs) :
    TauTo (r.run (ITree.bind (Vellvm.Utils.ListUtil.map_monad
      (fun te => denote_exp' (some te.1) te.2) es) k) s) (r.run (k vs) s) := by
  match es, h with
  | [], h =>
    simp only [atomVal5L, Option.some.injEq] at h; subst h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | (t, e) :: es, h =>
    rw [atomVal5L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind]
      refine (VRun_atom5 r (some t) e _ s v hv).trans ?_
      refine (VRun_atom5L r es _ s vs' hvs).trans (.of_eq ?_)
      simp only [bind_ret_l]
    · cases h
end

/-! ## Constants: `zeroinitializer`, floating-point literals and aggregates (proofs) -/

section ConstF5
open Equiv.Bridge (TyRelList ValRelFields)
open Equiv.Sim.InstrF2 (atomVal2)
open LLVM2Lean.IR (Const)

mutual
/-- `InstrF2.zero_rel` at F5's pointer-free register types: `zeroinitializer` at `float`/`double` is
Vellvm's `+0.0` (`default_dvalue_of_dtyp`, `DynamicValues.lean:1379-1380`) against zero bits. -/
theorem zero_rel5 {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
    Equiv.Corr.tyD5 dt = true → Equiv.Corr.ptrFreeD dt = true →
    ∃ dv, default_dvalue_of_dtyp dt = raise_ret dv ∧ ValRel ι dt dv (Val.zeroOf t)
  | _, _, .int sz, _, _ => ⟨_, Equiv.Sim.InstrF2.zero_int sz⟩
  | _, _, .byte _, hd, _ | _, _, .void, hd, _ => by simp [Equiv.Corr.tyD5] at hd
  | _, _, .ptr, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, .fp v f hf, hd, _ => by
    cases v <;> simp [Equiv.Corr.tyD5] at hd <;> cases hf
    · refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl, ?_⟩
      have h := ValRel.float (ι := ι) Floats.Float32.zero
      have h0 : Equiv.Bridge.Float.toBits32 Floats.Float32.zero = 0 := by decide +kernel
      rw [h0] at h; exact h
    · refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl, ?_⟩
      have h := ValRel.double (ι := ι) (Floats.Float32.to_double Floats.Float32.zero)
      have h0 : Equiv.Bridge.Float.toBits64 (Floats.Float32.to_double Floats.Float32.zero) = 0 := by
        decide +kernel
      rw [h0] at h; exact h
  | _, _, .struct p dts ts h, hd, hp => by
    cases p
    · obtain ⟨vs, hvs, hr⟩ := zero_relL5 (ι := ι) h (by simpa [Equiv.Corr.tyD5] using hd)
        (by simpa [Equiv.Corr.ptrFreeD] using hp)
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hvs]; rfl, ?_⟩
      exact .struct false dts vs _ hr
    · simp [Equiv.Corr.tyD5] at hd
  | _, _, .arr n dt t h, hd, hp => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel5 (ι := ι) h (by simpa [Equiv.Corr.tyD5] using hd)
      (by simpa [Equiv.Corr.ptrFreeD] using hp)
    refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
    rw [Equiv.Sim.InstrF2.repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]
    simp only [Val.zeroOf, LLVM2Lean.IR.Val.fill]
    exact .arr n dt t _ _ h (by simp) (Equiv.Sim.InstrF2.ValRelElts.replicate hr _)
  | _, _, .vec n dt t h, hd, _ => by
    cases h with
    | int sz =>
      obtain ⟨hdv, hr⟩ := Equiv.Sim.InstrF2.zero_int (ι := ι) sz
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
      rw [Equiv.Sim.InstrF2.repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]
      simp only [Val.zeroOf, LLVM2Lean.IR.Val.fill]
      exact .vec n _ _ _ _ (.int sz) (by simp) (Equiv.Sim.InstrF2.ValRelElts.replicate hr _)
    | _ => simp [Equiv.Corr.tyD5] at hd
theorem zero_relL5 {ι : PtrMap} :
    ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    Equiv.Corr.tyD5L dts = true → Equiv.Corr.ptrFreeDL dts = true →
    ∃ vs, Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp dts = raise_ret vs ∧
      ValRelFields ι dts vs (Val.fillList Equiv.Sim.InstrF2.zL ts)
  | _, _, .nil, _, _ => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs, hd, hp => by
    simp only [Equiv.Corr.tyD5L, Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at hd hp
    obtain ⟨v, hv, hr⟩ := zero_rel5 (ι := ι) h hd.1 hp.1
    obtain ⟨vs, hvs, hrs⟩ := zero_relL5 (ι := ι) hs hd.2 hp.2
    refine ⟨v :: vs, by simp only [Vellvm.Utils.ListUtil.map_monad, hv, hvs]; rfl, .cons hr hrs⟩
end


/-- The element types of a homogeneous literal are pointer-free when the element type is. -/
theorem pf_of_elts {de : dtyp} {es : List (dtyp × exp dtyp)} (he : ∀ x ∈ es, x.1 = de)
    (hp : Equiv.Corr.ptrFreeD de = true) : Equiv.Corr.ptrFreeDL (es.map Prod.fst) = true := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    simp only [List.map_cons, Equiv.Corr.ptrFreeDL, Bool.and_eq_true]
    exact ⟨by rw [he x (by simp)]; exact hp, ih (fun y hy => he y (by simp [hy]))⟩

section Const
variable {H : Type} [LHeap H] [Who]

/-- A `float`/`double` literal (`ConstRel.fp`): Vellvm's parse against the bitcast of its bits. -/
theorem fp_sim5 {ι : PtrMap} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {v : floating_point_variant} {f : LLVM2Lean.IR.FTy} {fs : float_syntax} {k : BitVec f.width}
    (hf : Equiv.Corr.fpArith? v = some f) (hk : Equiv.Corr.fpLit? v fs = some k.toNat) :
    ∃ (dv : dvalue) (w : Val),
      atomVal5 l genv (some (.DTYPE_Base (.DTYPE_FP v))) (.EXP_Float fs) = some dv ∧
      (Const.eval (.cast .bitcast {} (.int f.width) (.fp f) (.int f.width k)) : MG H Val) = pure w ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP v)) dv w := by
  cases v <;> simp [Equiv.Corr.fpArith?] at hf <;> subst hf
  · simp only [Equiv.Corr.fpLit?, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, hxk⟩ := hk
    have : k = Equiv.Bridge.Float.toBits32 x := BitVec.eq_of_toNat_eq hxk.symm
    subst this
    refine ⟨_, _, ?_, ?_, ValRel.float x⟩
    · simp [atomVal5, denote_float_syntax_as_float, hx]; rfl
    · simp [LLVM2Lean.IR.Const.eval, LLVM2Lean.IR.castVal, LLVM2Lean.IR.bitcastVal,
        LLVM2Lean.IR.bitcastLanesVal, LLVM2Lean.IR.Ty.bitLanes, LLVM2Lean.IR.FTy.width,
        LLVM2Lean.IR.Val.bitLanes, LLVM2Lean.IR.provRes]
  · simp only [Equiv.Corr.fpLit?, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, hxk⟩ := hk
    have : k = Equiv.Bridge.Float.toBits64 x := BitVec.eq_of_toNat_eq hxk.symm
    subst this
    refine ⟨_, _, ?_, ?_, ValRel.double x⟩
    · simp [atomVal5, denote_float_syntax_as_float, hx]; rfl
    · simp [LLVM2Lean.IR.Const.eval, LLVM2Lean.IR.castVal, LLVM2Lean.IR.bitcastVal,
        LLVM2Lean.IR.bitcastLanesVal, LLVM2Lean.IR.Ty.bitLanes, LLVM2Lean.IR.FTy.width,
        LLVM2Lean.IR.Val.bitLanes, LLVM2Lean.IR.provRes]

open Equiv.Corr (ConstRel ConstsRel ZeroConst) in
mutual
/-- **A pointer-free F5 constant** (`InstrF2.const_sim2` with `float`/`double` literals and
fields). -/
theorem const_sim5 {ι : PtrMap} {m : Module} {l : local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c → Equiv.Corr.atomD5 gl e = true →
    Equiv.Corr.tyD5 dt = true → Equiv.Corr.ptrFreeD dt = true →
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      (Const.eval c : MG H Val) = pure w ∧ ValRel ι dt dv w
  | _, _, _, .int (sz := sz) (x := x), _, _, _ => by
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := H) (ι := ι) (l := l)
      (ConstRel.int (m := m) (sz := sz) (x := x)) rfl rfl
    exact ⟨dv, w, atomVal5_of_atomVal2 _ _ _ h1, h2, h3⟩
  | _, _, _, .bool (b := b), _, _, _ => by
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := H) (ι := ι) (l := l)
      (ConstRel.bool (m := m) (b := b)) rfl rfl
    exact ⟨dv, w, atomVal5_of_atomVal2 _ _ _ h1, h2, h3⟩
  | _, _, _, .undef ht, _, _, _ =>
    ⟨_, _, by simp [atomVal5, atomVal3, atomVal2, atomVal], by simp [Const.eval],
      Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .poison ht, _, _, _ =>
    ⟨_, _, by simp [atomVal5, atomVal3, atomVal2, atomVal], by simp [Const.eval],
      Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .zero ht hz, _, hd, hp => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel5 (ι := ι) ht hd hp
    refine ⟨dv, _, by simp [atomVal5, atomVal3, atomVal2, hdv], ?_, hr⟩
    cases hz with
    | zero => simp [Const.eval]
    | int w => cases ht; simp [Const.eval]; rfl
    | null => cases ht; simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .fp hf hk, _, _, _ => fp_sim5 hf hk
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, hd, hp => by
    subst hdts
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim5 (ι := ι) (l := l) (genv := genv) hcs
      (by simpa [Equiv.Corr.atomD5] using ha) (by simpa [Equiv.Corr.ptrFreeD] using hp)
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws,
      by simp [atomVal5, hv], by simp [Const.eval, hw], ValRel.canonicalize_agg ?_⟩
    exact .struct false _ vs ws hr
  | _, _, _, .array (n := n) (de := de) (es := es) ht he hne hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim5 (ι := ι) (l := l) (genv := genv) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, by simp [atomVal5, hv],
      by simp [Const.eval, hw], ?_⟩
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim5 (ι := ι) (l := l) (genv := genv) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, by simp [atomVal5, hv],
      by simp [Const.eval, hw], ?_⟩
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.vec n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim5 (ι := ι) (l := l) (genv := genv) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨DVALUE_Array false vs, .agg ws, by simp [atomVal5, hv], by simp [Const.eval, hw], ?_⟩
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he)
  | _, _, _, .null, _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .func .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .global .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .decl .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .packedStruct .., _, hd, _ => by simp [Equiv.Corr.tyD5] at hd
  | _, _, _, .splat .., ha, _, _ => by simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
theorem consts_sim5 {ι : PtrMap} {m : Module} {l : local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, ConstsRel m es cs →
    Equiv.Corr.atomD5L gl es = true → Equiv.Corr.ptrFreeDL (es.map Prod.fst) = true →
    ∃ (vs : List dvalue) (ws : List Val), atomVal5L l genv es = some vs ∧
      (Const.evalList cs : MG H (List Val)) = pure ws ∧ ValRelFields ι (es.map Prod.fst) vs ws
  | _, _, .nil, _, _ => ⟨[], [], rfl, by simp [Const.evalList], .nil⟩
  | _, _, .cons hc hcs, ha, hp => by
    simp only [Equiv.Corr.atomD5L, List.map_cons, Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at ha hp
    obtain ⟨v, w, hv, hw, hr⟩ := const_sim5 (ι := ι) (l := l) (genv := genv) hc ha.1.2 ha.1.1 hp.1
    obtain ⟨vs, ws, hvs, hws, hrs⟩ := consts_sim5 (ι := ι) (l := l) (genv := genv) hcs ha.2 hp.2
    exact ⟨v :: vs, w :: ws, by simp [atomVal5L, hv, hvs], by simp [Const.evalList, hw, hws],
      .cons hr hrs⟩
end
end Const
end ConstF5

/-! ## The operand lemmas -/

section Opd
variable [Who]

/-- **A pointer-free F5 operand** (the float operation step's shape): a typed F5 atom at a
pointer-free type (`ptrFreeD`: integers, `float`/`double`, aggregates and integer vectors of them)
has related values, LLVM2Lean's by `pure` at every heap type `H`; no locals or globals invariant is
needed (no pointer leaf). -/
theorem opd_sim5_pf {H : Type} [LHeap H] {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {l : local_env} {ρ : Env} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd}
    {t : LLVM2Lean.IR.Ty} {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpf : Equiv.Corr.ptrFreeD dt = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      (LLVM2Lean.IR.Opd.eval ρ oc : MG H Val) = pure w ∧ ValRel ι dt dv w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    exact ⟨dv, w, by simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      LLVM2Lean.IR.Opd.eval_loc hρ, hv⟩
  | const hK =>
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ha
    obtain ⟨dv, w, h1, h2, h3⟩ :=
      const_sim5 (H := H) (ι := ι) (l := l) (genv := genv) hK ha.2 ha.1 hpf
    exact ⟨dv, w, h1, by simpa [LLVM2Lean.IR.Opd.eval] using h2, h3⟩

/-- **An F5 operand** (`RelF4.opd_sim4` at `tatomD5`): its Vellvm value (`atomVal5`), LLVM2Lean's
value (`EvalsTo`), related, with every pointer leaf `LivePtr4` and no provenance-free pointer. -/
theorem opd_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD5 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ oc o s w ∧ ValRel μ.ι dt dv w ∧
      (∀ p, PtrIn p dv → LivePtr4 μ s.mem p) ∧
      Equiv.Whole.RelF3.valNoprov w = false := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    have hex : ex ≠ some x := fun h => hxa x h rfl
    exact ⟨dv, w, by simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv,
      fun p hp => hL.1 x dv hl hex p hp,
      hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))⟩
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, hnl⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
        cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
          Equiv.Corr.atomD3, Equiv.Corr.atomD]
      obtain ⟨a, w, hav, hev, halt, -⟩ :=
        Equiv.Sim.InstrF4Mem.addr_opd4 o hE (.const hK) ha4 hL hxa hG hgo hc
      refine ⟨a, .ptr w, atomVal5_of_atomVal4 hav, hev, ?_⟩
      rcases halt with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
      · exact ⟨ValRel.poison _ (.ptr 0) rfl, fun _ h => (by cases h), rfl⟩
      · exact ⟨.ptr _ _ (.nullBlock addr), fun p h => .inr (.inr (.inr (by cases h; rfl))), rfl⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb), fun p h => by cases h; exact hlv.live4, rfl⟩
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · obtain ⟨dv, w, h1, h2, h3⟩ :=
        opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv) hE (.const hK) ha hpf ht hc
      obtain ⟨hn1, hn2⟩ := noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)
      exact ⟨dv, w, h1, Equiv.Sim.InstrF4Mem.EvalsTo.of_pure h2, h3,
        fun p hp => (hn1 p hp).elim, hn2⟩

end Opd

end Equiv.Sim.OpdF5
