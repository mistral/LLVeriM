import Equiv.Ops.MainEntryF4Init
import Equiv.Ops.LayoutMemTyF5
import Equiv.Corr.FragmentF5
import Equiv.Sim.InstrF2

/-!
# `GInit` for F5 globals

`MemInvInitF4Defs.ModF4.ok` admits, besides F4's globals (an F2 atom at a byte-sized memory type,
`LayoutMemTy.byteTy`), F5's (an F5 atom, `Corr.atomD5`, at an F5 memory type, `Corr.memTyD5`:
`float`/`double` leaves and their literals). This file gives the F5 clause what `GInitF4` gives the
F4 clause:

* `OkF4`/`OkF5`: the two clauses of `ModF4.ok`, on one global (`gl`: the globals' names, for `@g`
  inside an F5 atom).
* `byteTy5_of_memTyD5'`: an F5 memory type is an F5 layout type (`LayoutMemTyF5.byteTy5`), so
  `LayoutMemTyF5.good5` gives it LLVM2Lean's `Ty` with `LayoutMemTy.Good`.
* `dtyp_eqb_void_of_memTyD5'`: an F5 memory type is not `void`.
* `ginit_of_const5`: `GInitF4.ginit_of_const` at the F5 clause: `GInit` with Vellvm's value `v` and
  bytes `bs`, LLVM2Lean's constant evaluates to a related `w`, and `encode t w` is related to `bs`.

Duplication: `byteTy5_of_memTyD5'` and `dtyp_eqb_void_of_memTyD5'` restate
`Sim.MemF5Helpers.byteTy5_of_memTyD5`/`dtyp_eqb_void_of_memTyD5`, which sit above `GInitF4` in the
import graph (`MemF5Helpers` imports `MemInvInitF4Defs`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Ops.MainEntryF4
open Equiv.Corr (ConstRel atomD2 atomD5 memTyD5)
open Equiv.Bridge (PtrMap TyRel ValRel TyRelList ValRelFields)
open LLVM2Lean.IR (Val Const MG)

set_option autoImplicit false

namespace Equiv.Ops.GInitF5

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **F4's clause of `ModF4.ok`** on a global: its initialiser is an F2 atom, at a byte-sized memory
type. -/
abbrev OkF4 (g : global dtyp) : Prop :=
  (∀ e, g.g_exp = some e → atomD2 e = true) ∧ Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true

/-- **F5's clause of `ModF4.ok`** on a global, `gl` the module's global names: its initialiser is an
F5 atom, at an F5 memory type (`Corr.globalOkD5`'s two conjuncts on them). -/
abbrev OkF5 (gl : List global_id) (g : global dtyp) : Prop :=
  (∀ e, g.g_exp = some e → atomD5 gl e = true) ∧ memTyD5 g.g_typ = true

mutual
/-- `memTyD5` is stricter than `LayoutMemTyF5.byteTy5` (`MemF5Helpers.byteTy5_of_memTyD5`). -/
theorem byteTy5_of_memTyD5' : (dt : dtyp) → memTyD5 dt = true →
    Equiv.Ops.LayoutMemTyF5.byteTy5 dt = true
  | .DTYPE_Base b, h => by
      cases b with
      | DTYPE_FP v => cases v <;> simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
      | _ => simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
  | .DTYPE_Array true n t, h => by
      cases t with
      | DTYPE_Base b =>
        cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
        omega
      | _ => simp [Equiv.Corr.memTyD5] at h
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTy5]
      exact byteTy5_of_memTyD5' t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTy5]
      exact byteTyL5_of_memTyD5L' ts h.2
  | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD5] at h
/-- `byteTy5_of_memTyD5'` on every field. -/
theorem byteTyL5_of_memTyD5L' : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true →
    Equiv.Ops.LayoutMemTyF5.byteTyL5 ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTyL5, Bool.and_eq_true]
      exact ⟨byteTy5_of_memTyD5' t h.1, byteTyL5_of_memTyD5L' ts h.2⟩
end

/-- **An F5 memory type is not `void`** (`MemF5Helpers.dtyp_eqb_void_of_memTyD5`). -/
theorem dtyp_eqb_void_of_memTyD5' {t : dtyp} (h : memTyD5 t = true) :
    dtyp_eqb t (DTYPE_Base DTYPE_Void) = false := by
  cases t with
  | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
  | _ => rfl

/-- **An F5 memory type has LLVM2Lean's layout** (`LayoutMemTy.good` at F5's clause). -/
theorem good_of_memTyD5 (dt : dtyp) (h : memTyD5 dt = true) :
    ∃ t, Equiv.Ops.LayoutMemTy.Good dt t :=
  Equiv.Ops.LayoutMemTyF5.good5 dt (byteTy5_of_memTyD5' dt h)

mutual
/-- A memory type of F5 is pointer-free (`InstrF5Mem.ptrFreeD_of_memTyD5`). -/
theorem ptrFreeD_of_memTyD5' : (dt : dtyp) → memTyD5 dt = true → Equiv.Corr.ptrFreeD dt = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Corr.ptrFreeD]
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeD_of_memTyD5' t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeDL_of_memTyD5L' ts h.2
  | .DTYPE_Array true n (.DTYPE_Base b), h => by
      cases b <;> simp [Equiv.Corr.memTyD5] at h <;> rfl
  | .DTYPE_Array true n (.DTYPE_Array _ _ _), h | .DTYPE_Array true n (.DTYPE_Struct _ _), h
  | .DTYPE_Struct true _, h => by
      simp [Equiv.Corr.memTyD5] at h
/-- `ptrFreeD_of_memTyD5'` on field lists. -/
theorem ptrFreeDL_of_memTyD5L' : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      simp only [Equiv.Corr.ptrFreeDL, ptrFreeD_of_memTyD5' t h.1, ptrFreeDL_of_memTyD5L' ts h.2,
        Bool.and_self]
end

/-! ## The top-level denotation of an F5 constant -/

theorem topRet_EOU5 (r : EOU dvalue) (v : dvalue) (h : r = .raise_ret v) (s : FusedS) :
    TopRet (EOU_to_itree r : MCFGtop dvalue) s s v := by
  subst h; simp only [EOU_to_itree, ITree.pure_eq]; exact TopRet.ret v s

theorem topRet_pure5 {R : Type} (v : R) (s : FusedS) : TopRet (pure v : MCFGtop R) s s v := by
  simp only [ITree.pure_eq]; exact TopRet.ret v s

mutual
/-- `InstrF2.zero_rel` at F5's pointer-free register types (`OpdF5.zero_rel5`). -/
theorem zero_rel5' {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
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
    · obtain ⟨vs, hvs, hr⟩ := zero_relL5' (ι := ι) h (by simpa [Equiv.Corr.tyD5] using hd)
        (by simpa [Equiv.Corr.ptrFreeD] using hp)
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hvs]; rfl, ?_⟩
      exact .struct false dts vs _ hr
    · simp [Equiv.Corr.tyD5] at hd
  | _, _, .arr n dt t h, hd, hp => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel5' (ι := ι) h (by simpa [Equiv.Corr.tyD5] using hd)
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
/-- `zero_rel5'` on field lists. -/
theorem zero_relL5' {ι : PtrMap} :
    ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    Equiv.Corr.tyD5L dts = true → Equiv.Corr.ptrFreeDL dts = true →
    ∃ vs, Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp dts = raise_ret vs ∧
      ValRelFields ι dts vs (Val.fillList Equiv.Sim.InstrF2.zL ts)
  | _, _, .nil, _, _ => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs, hd, hp => by
    simp only [Equiv.Corr.tyD5L, Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at hd hp
    obtain ⟨v, hv, hr⟩ := zero_rel5' (ι := ι) h hd.1 hp.1
    obtain ⟨vs, hvs, hrs⟩ := zero_relL5' (ι := ι) hs hd.2 hp.2
    refine ⟨v :: vs, by simp only [Vellvm.Utils.ListUtil.map_monad, hv, hvs]; rfl, .cons hr hrs⟩
end

/-- The element types of a homogeneous literal are pointer-free when the element type is
(`OpdF5.pf_of_elts`). -/
theorem pf_of_elts' {de : dtyp} {es : List (dtyp × exp dtyp)} (he : ∀ x ∈ es, x.1 = de)
    (hp : Equiv.Corr.ptrFreeD de = true) : Equiv.Corr.ptrFreeDL (es.map Prod.fst) = true := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    simp only [List.map_cons, Equiv.Corr.ptrFreeDL, Bool.and_eq_true]
    exact ⟨by rw [he x (by simp)]; exact hp, ih (fun y hy => he y (by simp [hy]))⟩

section Const
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]

/-- A `float`/`double` literal (`ConstRel.fp`, `OpdF5.fp_sim5` at the top level): its denotation
returns Vellvm's parse, related to the bitcast of its bits. -/
theorem fp_top5 {ι : PtrMap} {v : floating_point_variant} {f : LLVM2Lean.IR.FTy}
    {fs : float_syntax} {k : BitVec f.width}
    (hf : Equiv.Corr.fpArith? v = some f) (hk : Equiv.Corr.fpLit? v fs = some k.toNat) :
    ∃ (dv : dvalue) (w : Val),
      (∀ s, TopRet (denote_exp (some (.DTYPE_Base (.DTYPE_FP v))) (.EXP_Float fs)) s s dv) ∧
      (Const.eval (.cast .bitcast {} (.int f.width) (.fp f) (.int f.width k)) : MG H Val) = pure w ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP v)) dv w := by
  cases v <;> simp [Equiv.Corr.fpArith?] at hf <;> subst hf
  · simp only [Equiv.Corr.fpLit?, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, hxk⟩ := hk
    have : k = Equiv.Bridge.Float.toBits32 x := BitVec.eq_of_toNat_eq hxk.symm
    subst this
    refine ⟨_, _, fun s => ?_, ?_, ValRel.float x⟩
    · simp only [denote_exp]
      exact topRet_EOU5 _ _ (by simp [denote_float_syntax_as_float, hx] <;> rfl) s
    · simp [LLVM2Lean.IR.Const.eval, LLVM2Lean.IR.castVal, LLVM2Lean.IR.bitcastVal,
        LLVM2Lean.IR.bitcastLanesVal, LLVM2Lean.IR.Ty.bitLanes, LLVM2Lean.IR.FTy.width,
        LLVM2Lean.IR.Val.bitLanes, LLVM2Lean.IR.provRes]
  · simp only [Equiv.Corr.fpLit?, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, hxk⟩ := hk
    have : k = Equiv.Bridge.Float.toBits64 x := BitVec.eq_of_toNat_eq hxk.symm
    subst this
    refine ⟨_, _, fun s => ?_, ?_, ValRel.double x⟩
    · simp only [denote_exp]
      exact topRet_EOU5 _ _ (by simp [denote_float_syntax_as_float, hx] <;> rfl) s
    · simp [LLVM2Lean.IR.Const.eval, LLVM2Lean.IR.castVal, LLVM2Lean.IR.bitcastVal,
        LLVM2Lean.IR.bitcastLanesVal, LLVM2Lean.IR.Ty.bitLanes, LLVM2Lean.IR.FTy.width,
        LLVM2Lean.IR.Val.bitLanes, LLVM2Lean.IR.provRes]

open Equiv.Corr (ConstsRel ZeroConst) in
mutual
/-- **A pointer-free F5 constant at the top level** (`GInitF4.topRet_const` and `OpdF5.const_sim5`
in one): its denotation returns, from any state and without changing it, a value related to
LLVM2Lean's evaluation of the constant. -/
theorem const_top5 {ι : PtrMap} {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c → atomD5 gl e = true →
    Equiv.Corr.tyD5 dt = true → Equiv.Corr.ptrFreeD dt = true →
    ∃ (dv : dvalue) (w : Val), (∀ s, TopRet (denote_exp (some dt) e) s s dv) ∧
      (Const.eval c : MG H Val) = pure w ∧ ValRel ι dt dv w
  | _, _, _, .int (sz := sz) (x := x), _, _, _ => by
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := H) (ι := ι) (l := Maps.empty)
      (ConstRel.int (m := m) (sz := sz) (x := x)) rfl rfl
    refine ⟨dv, w, fun s => ?_, h2, h3⟩
    simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h1
    simp only [denote_exp]
    split at h1
    · rename_i v hv; cases h1; exact topRet_EOU5 _ _ hv s
    all_goals cases h1
  | _, _, _, .bool (b := b), _, _, _ => by
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := H) (ι := ι) (l := Maps.empty)
      (ConstRel.bool (m := m) (b := b)) rfl rfl
    refine ⟨dv, w, fun s => ?_, h2, h3⟩
    cases b <;> simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      Option.some.injEq] at h1 <;> subst h1 <;> simp only [denote_exp] <;> exact topRet_pure5 _ s
  | _, _, _, .undef (dt := dt) ht, _, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s => by simp only [denote_exp]; exact topRet_pure5 _ s,
      by simp [Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .poison (dt := dt) ht, _, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s => by simp only [denote_exp]; exact topRet_pure5 _ s,
      by simp [Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .zero ht hz, _, hd, hp => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel5' (ι := ι) ht hd hp
    refine ⟨dv, _, fun s => ?_, ?_, hr⟩
    · simp only [denote_exp]; exact topRet_EOU5 _ _ hdv s
    cases hz with
    | zero => simp [Const.eval]
    | int w => cases ht; simp [Const.eval]; rfl
    | null => cases ht; simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .fp hf hk, _, _, _ => fp_top5 hf hk
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, hd, hp => by
    subst hdts
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_top5 (ι := ι) hcs
      (by simpa [Equiv.Corr.atomD5] using ha) (by simpa [Equiv.Corr.ptrFreeD] using hp)
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws,
      fun s => ?_, by simp [Const.eval, hw], ValRel.canonicalize_agg ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s) (topRet_pure5 _ s)
    · exact .struct false _ vs ws hr
  | _, _, _, .array (n := n) (de := de) (es := es) ht he hne hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_top5 (ι := ι) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts' he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, fun s => ?_,
      by simp [Const.eval, hw], ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_top5 (ι := ι) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts' he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, fun s => ?_,
      by simp [Const.eval, hw], ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.vec n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, hd, hp => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_top5 (ι := ι) hcs
      (by simpa [Equiv.Corr.atomD5] using ha)
      (pf_of_elts' he (by simpa [Equiv.Corr.ptrFreeD] using hp))
    refine ⟨DVALUE_Array false vs, .agg ws, fun s => ?_, by simp [Const.eval, hw], ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he)
  | _, _, _, .null, _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .func .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .global .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .decl .., _, _, hp => by simp [Equiv.Corr.ptrFreeD] at hp
  | _, _, _, .packedStruct .., _, hd, _ => by simp [Equiv.Corr.tyD5] at hd
  | _, _, _, .splat .., ha, _, _ => by simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `const_top5` on the fields of an aggregate literal. -/
theorem consts_top5 {ι : PtrMap} {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, ConstsRel m es cs →
    Equiv.Corr.atomD5L gl es = true → Equiv.Corr.ptrFreeDL (es.map Prod.fst) = true →
    ∃ (vs : List dvalue) (ws : List Val),
      (∀ s, TopRet (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp (some te.1) te.2) es)
        s s vs) ∧
      (Const.evalList cs : MG H (List Val)) = pure ws ∧ ValRelFields ι (es.map Prod.fst) vs ws
  | _, _, .nil, _, _ =>
    ⟨[], [], fun s => by simp only [Vellvm.Utils.ListUtil.map_monad]; exact TopRet.ret _ s,
      by simp [Const.evalList], .nil⟩
  | _, _, .cons hc hcs, ha, hp => by
    simp only [Equiv.Corr.atomD5L, List.map_cons, Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at ha hp
    obtain ⟨v, w, hv, hw, hr⟩ := const_top5 (ι := ι) hc ha.1.2 ha.1.1 hp.1
    obtain ⟨vs, ws, hvs, hws, hrs⟩ := consts_top5 (ι := ι) hcs ha.2 hp.2
    exact ⟨v :: vs, w :: ws, fun s => by
      simp only [Vellvm.Utils.ListUtil.map_monad]
      exact TopRet.seq (hv s) (TopRet.seq (hvs s) (topRet_pure5 _ s)),
      by simp [Const.evalList, hw, hws], .cons hr hrs⟩
end
end Const

section Ginit
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]

/-- **`GInit` from `Corr`'s constant relation, F5's clause** (`GInitF4.ginit_of_const` with
`atomD5`/`memTyD5` for `atomD2`/`byteTy`). A global whose initialiser is a `Corr` constant that is
an F5 atom (`ConstRel` with `atomD5 gl`), at an F5 memory type (`memTyD5`), has the initialiser
premise `GInit` at Vellvm's value `v` and its serialisation `bs`. On LLVM2Lean's side the constant
evaluates to a related `w` whose encoding at the corresponding `Ty` is related to `bs` byte by
byte. -/
theorem ginit_of_const5 (ι : Equiv.Bridge.PtrMap) {m : LLVM2Lean.IR.Module} {gl : List global_id}
    (g : global dtyp) (e : exp dtyp) (c : LLVM2Lean.IR.Const) (hge : g.g_exp = some e)
    (hc : ConstRel m g.g_typ e c) (ha : atomD5 gl e = true) (hb : memTyD5 g.g_typ = true) :
    ∃ (v : dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) (w : LLVM2Lean.IR.Val) (t : LLVM2Lean.IR.Ty),
      GInit g v bs ∧ (LLVM2Lean.IR.Const.eval c : LLVM2Lean.IR.MG H LLVM2Lean.IR.Val) = pure w ∧
      Equiv.Bridge.ValRel ι g.g_typ v w ∧ Equiv.Ops.LayoutMemTy.Good g.g_typ t ∧
      Equiv.Ops.BytesRel ι bs (LLVM2Lean.IR.encode t w) := by
  have hd := Equiv.Corr.memTyD5_tyD5 _ hb
  have hp := ptrFreeD_of_memTyD5' _ hb
  obtain ⟨v, w, hv, hw, hr⟩ := const_top5 (H := H) (ι := ι) hc ha hd hp
  obtain ⟨t, hgood⟩ := good_of_memTyD5 _ hb
  obtain ⟨ht, hlay, hlo, hbv, hst⟩ := hgood
  obtain ⟨vbs, k, hacc, -, hbr⟩ := Equiv.Ops.ser_ok ι hr t ht hlo hbv hst []
  refine ⟨v, vbs, w, t, ⟨e, hge, hv, ?_, ?_⟩, hw, hr, ⟨ht, hlay, hlo, hbv, hst⟩, hbr⟩
  · simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, hacc, List.append_nil]
    show raise_ret ((vbs.reverse).reverseAux []) = _
    simp [List.reverseAux_eq]
  · rw [SS, hbr.length, LLVM2Lean.IR.length_encode, hlay.1]

end Ginit

end Equiv.Ops.GInitF5
