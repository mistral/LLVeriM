import Equiv.Whole.EntryF6PtrLow
import Equiv.Ops.GInitF5

/-!
# F6 entry with pointer globals: every initialiser meets `GInit6`

`globInitPtr6_of_F6` proves `EntryF6Defs.GlobInitPtr6 (lower p)` for
every `InF6` program with a correspondence (`CorrP p m`): at every global environment binding each
global to a pointer with one allocation id (`GenvBindsG`), each global's initialiser runs to a
value whose serialisation has the global's store size (`GInit6`).

* `const_top6`: `GInitF5.const_top5` without its pointer-free premise and without LLVM2Lean's
  `Const.eval`. A `Corr` constant that is an F5 atom over the global names `gl`, at an F5 register
  type (`tyD5`), denotes, from any state whose global environment binds `gl`'s names to pointers,
  a value related (`ValRel`) to some LLVM2Lean value. The pointer map is `ιAll`, which sends every
  allocation id to block 1: the relation only serves `MemAgg.ser_ok`'s serialisation, whose byte
  count does not depend on the map. `null` and `zeroinitializer`'s pointers are `PtrRel.nullBlock`,
  `@h` reads `h`'s binding (`TopRet.gread`) and is `PtrRel.alloc`. A `@h` naming a function or a
  declaration (`ConstRel.func`/`decl`) is read the same way: `atomD5` puts `h` among the globals.
* `zero_rel6`: `GInitF5.zero_rel5'` with a `ptr` case (`null`).
* `good6`: `LayoutMemTyF5.good5` at `memTyD6` (`ptr`: 8 bytes aligned 8, `ptr_lay`).
* `ginit6_of_const6`: `GInit6` from the three, as `GInitF5.ginit_of_const5`.
* `initLeaves6_F6`: `hini` at F6 (`InitLeaves6Stmt`'s body, `InitLeaves6At p`) for
  every `InF6` program with `CorrP p m`, with no premise left. `InitLeaves6Stmt` itself quantifies
  over `InF6` programs without `CorrP`, and `GlobInitPtr6` needs `CorrP`'s `ConstRel` (an `InF6`
  global such as `@g = global i32 %x` has no `GInit6`), so it stays the conditional
  `initLeaves6_of_gi`.
* `globalsLow6_F6`: `GlobalsLow6Stmt`'s body (`GlobalsLow` at `VPre`'s global environment) for
  every `InF6` program with `CorrP p m`, likewise with no premise left.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Global Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Equiv.Ops.MainEntryF4
open Equiv.Ops.GInitF5 (topRet_EOU5 topRet_pure5)
open Equiv.Corr (ConstRel ConstsRel ZeroConst atomD5 tyD5 CorrP lower)
open Equiv.Bridge (PtrMap PtrRel TyRel ValRel TyRelList ValRelFields)
open Equiv.Whole.EntryF6Defs (memTyD6 memTyD6L GInit6 GlobInitPtr6 GenvBindsG iniOf6 ginit6_iniOf6)
open Equiv.Fragment (InF6)
open LLVM2Lean.IR (Val Const)

set_option autoImplicit false

namespace Equiv.Whole.EntryF6PtrInit

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The pointer map sending every allocation id to block 1 at base 0: every pointer with one
allocation id is related (`PtrRel.alloc`). -/
def ιAll : PtrMap := ⟨fun _ => some (1, Z.ofInt 0)⟩

/-! ## Types -/

mutual
/-- An F6 memory type is an F5 register type (`Corr.memTyD5_tyD5` with `ptr`). -/
theorem memTyD6_tyD5 : (t : dtyp) → memTyD6 t = true → tyD5 t = true
  | .DTYPE_Base b, h => by
    cases b with
    | DTYPE_FP v => cases v <;> simp_all [memTyD6, tyD5]
    | _ => simp_all [memTyD6, tyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [memTyD6, tyD5]
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false _ t, h => by
    simp only [memTyD6, tyD5, Bool.and_eq_true] at h ⊢; exact memTyD6_tyD5 t h.2
  | .DTYPE_Struct false ts, h => by
    simp only [memTyD6, tyD5, Bool.and_eq_true] at h ⊢; exact memTyD6L_tyD5L ts h.2
  | .DTYPE_Struct true _, h => by simp [memTyD6] at h
/-- `memTyD6_tyD5` on every field. -/
theorem memTyD6L_tyD5L : (ts : List dtyp) → memTyD6L ts = true → Equiv.Corr.tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyD6L, Equiv.Corr.tyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD6_tyD5 t h.1, memTyD6L_tyD5L ts h.2⟩
end

/-- **`ptr` has the same layout on both sides**: store size 8, alignment 8 (`LayEq`). -/
theorem ptr_lay : Equiv.Ops.LayoutMemTy.LayEq (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := by
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]; decide
  · rw [Dtyp_alignment.eq_def]; decide

open Equiv.Ops.LayoutMemTy (Good LayEqL arr_lay struct_lay nodeOk_of fieldsOk_of) in
mutual
/-- **`good` at F6** (`LayoutMemTyF5.good5` with a `ptr` leaf): an F6 memory type has LLVM2Lean's
`Ty` with every premise of `MemAgg.ser_ok` (`LayoutMemTy.Good`). -/
theorem good6 : ∀ dt : dtyp, memTyD6 dt = true → ∃ t, Good dt t
  | .DTYPE_Base .DTYPE_Pointer, _ =>
      ⟨.ptr 0, rfl, ptr_lay, by simp only [Equiv.Ops.layoutOk?]; exact nodeOk_of rfl ptr_lay,
        trivial, rfl⟩
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_I sz), h =>
      Equiv.Ops.LayoutMemTyF5.good5 _ (by simpa [memTyD6, Equiv.Ops.LayoutMemTyF5.byteTy5] using h)
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), h => by
      apply Equiv.Ops.LayoutMemTyF5.good5
      simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTy5, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, h.2⟩
  | .DTYPE_Array false n e, h => by
      have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 e he
      have hl' := arr_lay n e t hl
      refine ⟨.arr n.toNat t, by simp [Equiv.Bridge.toTy?, ht], hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of (by simp [Equiv.Bridge.toTy?, ht]) hl', rfl⟩, hlo⟩
  | .DTYPE_Struct false ds, h => by
      have hd : memTyD6L ds = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨ts, hts, hl, hlo, hbv, hst⟩ := goodL6 ds hd
      have hl' := struct_lay ds ts hl
      have ht : Equiv.Bridge.toTy? (.DTYPE_Struct false ds) = some (.struct false ts) := by
        simp [Equiv.Bridge.toTy?, hts]
      refine ⟨.struct false ts, ht, hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of ht hl', fieldsOk_of ds ts hts hl⟩, hlo⟩
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP .FP_half), h | .DTYPE_Base (.DTYPE_FP .FP_bfloat), h
  | .DTYPE_Base (.DTYPE_FP .FP_x86_fp80), h | .DTYPE_Base (.DTYPE_FP .FP_fp128), h
  | .DTYPE_Base (.DTYPE_FP .FP_ppc_fp128), h
  | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [memTyD6] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [memTyD6] at h
/-- `good6` on every field. -/
theorem goodL6 : ∀ ds : List dtyp, memTyD6L ds = true →
    ∃ ts, Equiv.Bridge.toTyList? ds = some ts ∧ LayEqL ds ts ∧
      Equiv.Ops.layoutOkList? ds = true ∧ Equiv.Ops.ByteVecsList ts ∧
      LLVM2Lean.IR.Ty.storableFields ts = true
  | [], _ => ⟨[], rfl, .nil, rfl, trivial, rfl⟩
  | d :: ds, h => by
      simp only [memTyD6L, Bool.and_eq_true] at h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 d h.1
      obtain ⟨ts, hts, hls, hlos, hbvs, hsts⟩ := goodL6 ds h.2
      refine ⟨t :: ts, by simp [Equiv.Bridge.toTyList?, ht, hts], .cons hl hls,
        by simp [Equiv.Ops.layoutOkList?, hlo, hlos], ⟨hbv, hbvs⟩,
        by simp [LLVM2Lean.IR.Ty.storableFields, hst, hsts]⟩
end

/-! ## Constants -/

/-- `null` at LLVM2Lean's zero pointer. -/
theorem valRel_null {ι : PtrMap} :
    ValRel ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer null))
      (Val.zeroOf (.ptr 0)) :=
  ValRel.ptr _ _ (PtrRel.nullBlock (Z.ofInt 0))

mutual
/-- **`zero_rel5'` with `ptr`** (whose zero is `null`): no pointer-free premise. -/
theorem zero_rel6 {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
    tyD5 dt = true →
    ∃ dv, default_dvalue_of_dtyp dt = raise_ret dv ∧ ValRel ι dt dv (Val.zeroOf t)
  | _, _, .ptr, _ => ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl, valRel_null⟩
  | _, _, .int sz, _ => ⟨_, Equiv.Sim.InstrF2.zero_int sz⟩
  | _, _, .byte _, hd | _, _, .void, hd => by simp [tyD5] at hd
  | _, _, .fp v f hf, hd => by
    cases v <;> simp [tyD5] at hd <;> cases hf
    · refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl, ?_⟩
      have h := ValRel.float (ι := ι) Floats.Float32.zero
      have h0 : Equiv.Bridge.Float.toBits32 Floats.Float32.zero = 0 := by decide +kernel
      rw [h0] at h; exact h
    · refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl, ?_⟩
      have h := ValRel.double (ι := ι) (Floats.Float32.to_double Floats.Float32.zero)
      have h0 : Equiv.Bridge.Float.toBits64 (Floats.Float32.to_double Floats.Float32.zero) = 0 := by
        decide +kernel
      rw [h0] at h; exact h
  | _, _, .struct p dts ts h, hd => by
    cases p
    · obtain ⟨vs, hvs, hr⟩ := zero_relL6 (ι := ι) h (by simpa [tyD5] using hd)
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hvs]; rfl, ?_⟩
      exact .struct false dts vs _ hr
    · simp [tyD5] at hd
  | _, _, .arr n dt t h, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel6 (ι := ι) h (by simpa [tyD5] using hd)
    refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
    rw [Equiv.Sim.InstrF2.repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]
    simp only [Val.zeroOf, LLVM2Lean.IR.Val.fill]
    exact .arr n dt t _ _ h (by simp) (Equiv.Sim.InstrF2.ValRelElts.replicate hr _)
  | _, _, .vec n dt t h, hd => by
    cases h with
    | int sz =>
      obtain ⟨hdv, hr⟩ := Equiv.Sim.InstrF2.zero_int (ι := ι) sz
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
      rw [Equiv.Sim.InstrF2.repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]
      simp only [Val.zeroOf, LLVM2Lean.IR.Val.fill]
      exact .vec n _ _ _ _ (.int sz) (by simp) (Equiv.Sim.InstrF2.ValRelElts.replicate hr _)
    | _ => simp [tyD5] at hd
/-- `zero_rel6` on field lists. -/
theorem zero_relL6 {ι : PtrMap} :
    ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    Equiv.Corr.tyD5L dts = true →
    ∃ vs, Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp dts = raise_ret vs ∧
      ValRelFields ι dts vs (Val.fillList Equiv.Sim.InstrF2.zL ts)
  | _, _, .nil, _ => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs, hd => by
    simp only [Equiv.Corr.tyD5L, Bool.and_eq_true] at hd
    obtain ⟨v, hv, hr⟩ := zero_rel6 (ι := ι) h hd.1
    obtain ⟨vs, hvs, hrs⟩ := zero_relL6 (ι := ι) hs hd.2
    refine ⟨v :: vs, by simp only [Vellvm.Utils.ListUtil.map_monad, hv, hvs]; rfl, .cons hr hrs⟩
end

/-- `genv` binds each name of `gl` to a pointer with one allocation id. -/
def BindsAll (gl : List global_id) (genv : global_env) : Prop :=
  ∀ h, gl.contains h = true → ∃ a aid,
    Maps.lookup h genv = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))

/-- A global name of `gl` reads its binding, a pointer related at `ιAll`. -/
theorem global_top6 {gl : List global_id} {genv : global_env} (hb : BindsAll gl genv) {s : string}
    (ha : atomD5 gl (.EXP_Ident (.ID_Global (.Name s))) = true) :
    ∃ (dv : dvalue) (w : Val),
      (∀ st : FusedS, st.2.2 = genv →
        TopRet (denote_exp (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Global (.Name s)))) st st dv) ∧
      ValRel ιAll (.DTYPE_Base .DTYPE_Pointer) dv w := by
  simp only [atomD5] at ha
  obtain ⟨a, aid, hl⟩ := hb _ ha
  refine ⟨_, _, fun st hst => ?_, ValRel.ptr _ _ (PtrRel.alloc a aid 1 (Z.ofInt 0) rfl)⟩
  simp only [denote_exp, lookup_id]
  exact TopRet.gread _ _ st (by rw [hst]; exact hl)

mutual
/-- **An F6 constant at the top level** (`GInitF5.const_top5` with pointer leaves, without
`Const.eval`): from a state whose global environment binds `gl`'s names (`BindsAll`), its
denotation returns, without changing the state, a value related at `ιAll` to an LLVM2Lean value. -/
theorem const_top6 {m : LLVM2Lean.IR.Module} {gl : List global_id} {genv : global_env}
    (hb : BindsAll gl genv) :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c → atomD5 gl e = true →
    tyD5 dt = true →
    ∃ (dv : dvalue) (w : Val),
      (∀ s : FusedS, s.2.2 = genv → TopRet (denote_exp (some dt) e) s s dv) ∧ ValRel ιAll dt dv w
  | _, _, _, .int (sz := sz) (x := x), _, _ => by
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨dv, w, h1, -, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := ιAll)
      (l := Maps.empty) (ConstRel.int (m := m) (sz := sz) (x := x)) rfl rfl
    refine ⟨dv, w, fun s _ => ?_, h3⟩
    simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h1
    simp only [denote_exp]
    split at h1
    · rename_i v hv; cases h1; exact topRet_EOU5 _ _ hv s
    all_goals cases h1
  | _, _, _, .bool (b := b), _, _ => by
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨dv, w, h1, -, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := ιAll)
      (l := Maps.empty) (ConstRel.bool (m := m) (b := b)) rfl rfl
    refine ⟨dv, w, fun s _ => ?_, h3⟩
    cases b <;> simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      Option.some.injEq] at h1 <;> subst h1 <;> simp only [denote_exp] <;> exact topRet_pure5 _ s
  | _, _, _, .undef (dt := dt) ht, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s _ => by simp only [denote_exp]; exact topRet_pure5 _ s,
      Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .poison (dt := dt) ht, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s _ => by simp only [denote_exp]; exact topRet_pure5 _ s,
      Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .zero ht _, _, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel6 (ι := ιAll) ht hd
    exact ⟨dv, _, fun s _ => by simp only [denote_exp]; exact topRet_EOU5 _ _ hdv s, hr⟩
  | _, _, _, .null, _, _ =>
    ⟨_, _, fun s _ => by simp only [denote_exp]; exact topRet_pure5 _ s, valRel_null⟩
  | _, _, _, .fp hf hk, _, _ => by
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨dv, w, h1, -, h3⟩ := Equiv.Ops.GInitF5.fp_top5 (H := LLVM2Lean.IR.Mem) (ι := ιAll) hf hk
    exact ⟨dv, w, fun s _ => h1 s, h3⟩
  | _, _, _, .func .., ha, _ => global_top6 hb ha
  | _, _, _, .global .., ha, _ => global_top6 hb ha
  | _, _, _, .decl .., ha, _ => global_top6 hb ha
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, _ => by
    subst hdts
    obtain ⟨vs, ws, hv, hr⟩ := consts_top6 hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws,
      fun s hs => ?_, ValRel.canonicalize_agg (.struct false _ vs ws hr)⟩
    simp only [denote_exp]; exact TopRet.seq (hv s hs) (topRet_pure5 _ s)
  | _, _, _, .array (n := n) (de := de) (es := es) ht he _ hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hr⟩ := consts_top6 hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, fun s hs => ?_, ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s hs) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hr⟩ := consts_top6 hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, fun s hs => ?_, ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s hs) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.vec n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hr⟩ := consts_top6 hb hcs (by simpa [atomD5] using ha)
    refine ⟨DVALUE_Array false vs, .agg ws, fun s hs => ?_, ?_⟩
    · simp only [denote_exp]; exact TopRet.seq (hv s hs) (topRet_pure5 _ s)
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he)
  | _, _, _, .packedStruct .., _, hd => by simp [tyD5] at hd
  | _, _, _, .splat .., ha, _ => by simp [atomD5, Equiv.Corr.atomD] at ha
/-- `const_top6` on the fields of an aggregate literal. -/
theorem consts_top6 {m : LLVM2Lean.IR.Module} {gl : List global_id} {genv : global_env}
    (hb : BindsAll gl genv) :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, ConstsRel m es cs →
    Equiv.Corr.atomD5L gl es = true →
    ∃ (vs : List dvalue) (ws : List Val),
      (∀ s : FusedS, s.2.2 = genv →
        TopRet (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp (some te.1) te.2) es) s s vs) ∧
      ValRelFields ιAll (es.map Prod.fst) vs ws
  | _, _, .nil, _ =>
    ⟨[], [], fun s _ => by simp only [Vellvm.Utils.ListUtil.map_monad]; exact TopRet.ret _ s, .nil⟩
  | _, _, .cons hc hcs, ha => by
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    obtain ⟨v, w, hv, hr⟩ := const_top6 hb hc ha.1.2 ha.1.1
    obtain ⟨vs, ws, hvs, hrs⟩ := consts_top6 hb hcs ha.2
    exact ⟨v :: vs, w :: ws, fun s hs => by
      simp only [Vellvm.Utils.ListUtil.map_monad]
      exact TopRet.seq (hv s hs) (TopRet.seq (hvs s hs) (topRet_pure5 _ s)), .cons hr hrs⟩
end

/-! ## `GInit6` -/

/-- **`GInit6` from `Corr`'s constant relation at F6** (`GInitF5.ginit_of_const5` with pointer
leaves): a global whose initialiser is a `Corr` constant that is an F5 atom over `gl`, at an F6
memory type, has `GInit6` at every global environment binding `gl`'s names. -/
theorem ginit6_of_const6 {m : LLVM2Lean.IR.Module} {gl : List global_id} {genv : global_env}
    (hb : BindsAll gl genv) (g : global dtyp) (e : exp dtyp) (c : Const) (hge : g.g_exp = some e)
    (hc : ConstRel m g.g_typ e c) (ha : atomD5 gl e = true) (hm : memTyD6 g.g_typ = true) :
    ∃ (v : dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte), GInit6 genv g v bs := by
  obtain ⟨v, w, hv, hr⟩ := const_top6 hb hc ha (memTyD6_tyD5 _ hm)
  obtain ⟨t, ht, hlay, hlo, hbv, hst⟩ := good6 _ hm
  obtain ⟨vbs, k, hacc, -, hbr⟩ := Equiv.Ops.ser_ok ιAll hr t ht hlo hbv hst []
  refine ⟨v, vbs, e, hge, hv, ?_, ?_⟩
  · simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, hacc, List.append_nil]
    show raise_ret ((vbs.reverse).reverseAux []) = _
    simp [List.reverseAux_eq]
  · rw [SS, hbr.length, LLVM2Lean.IR.length_encode, hlay.1]

/-- **`GlobInitPtr6` from `CorrWith`**: each global's initialiser is a `Corr` constant
(`GlobalRel`), an F5 atom over the global names at an F6 memory type (`EntryF6PtrLow.globalOkD6`),
so `ginit6_of_const6` gives `GInit6` at every global environment binding the globals
(`GenvBindsG`), and `iniOf6` is a witness. Only `CorrP`'s `CorrWith` part is read; the F6a
discharge (`F6FullNoInbF6a.noWildProv6_entry_proof`) uses this form. -/
theorem globInitPtr6_of_corrWith {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} (hp : InF6 p) (hw : Equiv.Corr.CorrWith ws (lower p) m) :
    GlobInitPtr6 (lower p) := by
  intro genv hgb g hg
  obtain ⟨gl, -, hrel⟩ := Equiv.Corr.forall2_mem_left hw.globals g hg
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hcr⟩, -⟩ := hrel
  have hok := Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp g hg
  have hb : BindsAll ((lower p).m_globals.map (·.g_ident)) genv := by
    intro h hh
    obtain ⟨g', hg', rfl⟩ : ∃ g' ∈ (lower p).m_globals, g'.g_ident = h := by simpa using hh
    exact hgb g' hg'
  obtain ⟨v, bs, hgi⟩ := ginit6_of_const6 hb g e c he hcr (hok.1 e he) hok.2
  exact ginit6_iniOf6 hgi

/-- **`GlobInitPtr6` for every `InF6` program with a correspondence**: `globInitPtr6_of_corrWith`
at `CorrP`'s `CorrWith` part. -/
theorem globInitPtr6_of_F6 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} (hp : InF6 p)
    (hc : CorrP p m) : GlobInitPtr6 (lower p) :=
  let ⟨⟨_, hw⟩, _⟩ := hc
  globInitPtr6_of_corrWith hp hw

/-- **(a) at every `InF6` program with a correspondence**, with no premise left:
`EntryF6PtrLow.initLeaves6At_of_gi` at `globInitPtr6_of_F6`. -/
theorem initLeaves6_F6 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} (hp : InF6 p)
    (hc : CorrP p m) : Equiv.Whole.EntryF6PtrLeaves.InitLeaves6At p :=
  Equiv.Whole.EntryF6PtrLow.initLeaves6At_of_gi hp (globInitPtr6_of_F6 hp hc)

/-- **`GlobalsLow6Stmt`'s body at every `InF6` program with a correspondence**, with no premise
left: `EntryF6PtrLow.globalsLow6At` at `globInitPtr6_of_F6`. `GlobalsLow6Stmt` itself quantifies
over `InF6` programs without `CorrP`, so, like `InitLeaves6Stmt`, it stays the premise form, and the
glue cites this per-program form. -/
theorem globalsLow6_F6 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} (hp : InF6 p)
    (hc : CorrP p m) :
    ∀ s0 : FusedS, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
      Equiv.Ops.MemInvInitF4.GlobalsLow (lower p) s0.2.2 :=
  Equiv.Whole.EntryF6PtrLow.globalsLow6At hp (globInitPtr6_of_F6 hp hc)

end Equiv.Whole.EntryF6PtrInit
