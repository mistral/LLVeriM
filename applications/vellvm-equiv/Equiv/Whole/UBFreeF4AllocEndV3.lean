import Equiv.Whole.UBFreeF4AlignLUBFree

/-!
# `allocend_v3i8.ll`: a `BadAllocEnd` position on Vellvm's run

`allocend_v3i8.ll` (D-0026, vector `alloca`) is
`%p = alloca <3 x i8>, align 4; %q = getelementptr i8, ptr %p, i64 3; store i8 7, ptr %q, align 1; …`.
This module proves `v3_pos`, the Vellvm half of `UBFreeF4Examples.v3_ubfree_not_allocEnd_stmt`:
from `@main`'s entry (`BadLogGlobalsReach.reach4_main0_entry`), the `alloca` and the `getelementptr`
are `VStep4` steps (no library head), and the next position, `store i8 7, ptr %q`, is a
`BadAllocEnd` position over `withLogG`. Vellvm's `alloca` logs `Store_size <3 x i8> = 3` bytes,
`%q` is the allocation's base plus 3, and the 1-byte store at offset 3 leaves `[0, 3)`.

The `UBFreeL` half (`ubfreeL_v3`) and the assembled statement use standard axioms only.
-/

namespace Equiv.Whole.UBFreeF4AllocEndV3

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Equiv.Sim
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE Reach4)
open Equiv.Whole.RunHypF3Reach (alloca_step alloca_al denote_exp'_gep)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]

abbrev v3P := UBFreeF4Examples.v3P
def v3V : VProg := vellvm_prog% "docs/hypotheses/ubfree/allocend_v3i8.v.ast"

set_option maxRecDepth 10000 in
theorem lower_v3 : lower v3P = v3V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [UBFreeF4Examples.v3P, v3V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 100000 in
theorem modF4_v3 : Equiv.Ops.MemInvInitF4.ModF4 (lower v3P) UBFreeF4Examples.v3M where
  globals := by rw [lower_v3]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_v3]; decide +kernel
  nodup := by rw [lower_v3]; decide +kernel
  noKernel := by decide +kernel

abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev v3t : dtyp := DTYPE_Array true 3 i8
abbrev pId : raw_id := Name (string% "p")
abbrev qId : raw_id := Name (string% "q")
abbrev al1 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev three : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D3 Decimal.Nil))
abbrev seven : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil)))
/-- `%p = alloca <3 x i8>, align 4`. -/
abbrev allocaP : instr_id × instr dtyp := (IId pId, INSTR_Alloca v3t [al4])
/-- `%q = getelementptr i8, ptr %p, i64 3`. -/
abbrev gepP : instr_id × instr dtyp :=
  (IId qId, INSTR_Op (OP_GetElementPtr gep_no_flags i8 (ptrT, EXP_Ident (ID_Local pId)) [(i64, EXP_Integer three)]))
/-- `store i8 7, ptr %q, align 1`. -/
abbrev storeP : instr_id × instr dtyp :=
  (IVoid 0, INSTR_Store (i8, seven) (ptrT, EXP_Ident (ID_Local qId)) [al1])

def v3Df : definition dtyp (cfg dtyp) := v3V.m_definitions[0]!
def v3b0 : block dtyp := (blks (df_instrs v3Df))[0]!
set_option maxRecDepth 10000 in
theorem v3defs : v3V.m_definitions = [v3Df] := by unfold v3Df v3V; rfl
set_option maxRecDepth 10000 in
theorem v3_code : ∃ mdA mdG mdS c, v3b0.blk_code = (allocaP, mdA) :: (gepP, mdG) :: (storeP, mdS) :: c :=
  ⟨_, _, _, _, rfl⟩

theorem ss_i8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 := by decide +kernel
theorem ss_v3 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v3t).toNat = 3 := by decide +kernel

/-! ## `i64 3` and its `gep_steps` -/

def dv3 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 three with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def isRet3 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false
theorem three_ret : isRet3 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 three) = true := by
  decide +kernel
theorem atom_three (l : _) : atomVal l (some i64) (EXP_Integer three) = some dv3 := by
  have h := three_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 three with
      | raise_ret v => some v
      | _ => none) = some dv3
  unfold dv3
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 three = r
  cases r <;> simp [isRet3]

def steps3 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == 3
  | _ => false
theorem three_steps : steps3 (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv3]) = true := by
  decide +kernel

theorem gep_three (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags i8 (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dv3] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt + 3 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := three_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv3] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [steps3, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- The `getelementptr` step: `%q` is `%p`'s address plus 3, with the same provenance. -/
theorem gep_step3 (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + 3 ∧
      RunsTo F (denote_instr (gepP, md) va) s ()
        (withLocals s (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_three a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local pId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_three _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-! ## The `BadAllocEnd` position -/

set_option maxRecDepth 100000 in
/-- **`allocend_v3i8.ll` reaches a `BadAllocEnd` position on Vellvm's run** (D-0026; the Vellvm half
of `v3_ubfree_not_allocEnd_stmt`). From `@main`'s entry, the `alloca <3 x i8>, align 4` and the
`getelementptr i8, ptr %p, i64 3` are `VStep4` steps, and the next position,
`store i8 7, ptr %q, align 1`, writes byte 3 of an allocation that Vellvm logs with
`Store_size <3 x i8> = 3` bytes. -/
theorem v3_pos : ∃ F x, Reach4 v3P F x ∧ BadAllocEnd F (withLogG (lower v3P) x) := by
  obtain ⟨mdA, mdG, mdS, c, hcode⟩ := v3_code
  obtain ⟨F, x, hR, hx, -, hl⟩ := BadLogGlobalsReach.reach4_main0_entry v3P
    UBFreeF4Examples.v3M v3Df v3b0 modF4_v3
    (by rw [lower_v3]; decide +kernel) (by rw [lower_v3]; decide +kernel)
    (by rw [lower_v3]; decide +kernel) (by rw [lower_v3]; decide +kernel)
    (by rw [lower_v3, v3defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold v3Df v3V; rfl) (by unfold v3Df v3V; rfl)
    (by unfold v3b0 v3Df v3V; rfl)
  have hxc : x.top.code = (allocaP, mdA) :: (gepP, mdG) :: (storeP, mdS) :: c := hx.trans hcode
  -- the alloca
  have hAl := alloca_al v3t 4 x.st.1 rfl
  generalize next_key_with_alignment _ _ = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes v3t))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, x.st.2) (Maps.add pId pv (locals x.st))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v3t, declAlign v3t [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have hrunA : RunsTo F (denote_instr (allocaP, mdA) x.top.va) x.st () s1 :=
    alloca_step F pId v3t [al4] mdA x.top.va rfl x.st σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := lower v3P) (F := F) x.top _ _ x.callers x.st s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the getelementptr
  let fr1 : VFrm := { x.top with code := (gepP, mdG) :: (storeP, mdS) :: c }
  obtain ⟨a', ha', hrunG⟩ := gep_step3 F mdG x.top.va s1 addr (some [aid]) hlp
  let pq : dvalue := DVALUE_Base (DVALUE_Pointer (a', some [aid]))
  let s2 := withLocals s1 (Maps.add qId pq (locals s1))
  have st2 := VStep.instr (q := lower v3P) (F := F) fr1 _ _ x.callers s1 s2 log1 log1 rfl rfl hrunG rfl
  have hlq : Maps.lookup qId (locals s2) = some pq := by
    simp only [s2, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  let x2 : VPos := ⟨{ fr1 with code := (storeP, mdS) :: c }, x.callers, s2, log1⟩
  have hn0 : GlueF4.NoLibHead (lower v3P) ⟨x.top, x.callers, x.st, x.log⟩ := by
    intro i c' h
    have h' : x.top.code = i :: c' := h
    rw [hxc] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by rw [lower_v3]; with_unfolding_all rfl⟩
  have hn1 : GlueF4.NoLibHead (lower v3P) ⟨fr1, x.callers, s1, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_v3]; with_unfolding_all rfl⟩
  have hR2 : Reach4 v3P F x2 :=
    hR.steps (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.step ⟨.inl ⟨st2, hn1⟩, rfl⟩ (.refl _)))
  have hle : (withLogG (lower v3P) x2).log aid = some le := by
    show (log1 aid).or _ = _; simp [log1]
  refine ⟨F, x2, hR2, i8, accAlign i8 [al1], ptrT, EXP_Ident (ID_Local qId), pq, a', aid, le, rfl,
    ?_, rfl, hle, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pq hlq
  · rw [ss_i8, ss_v3]
    show (decide (0 ≤ a'.toInt - addr.toInt) && decide (a'.toInt - addr.toInt + 1 ≤ 3)) = false
    rw [ha']; simp; omega

end Equiv.Whole.UBFreeF4AllocEndV3
