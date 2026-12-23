import Equiv.Whole.UBFreeF4AllocEndV3

/-!
# `gep_oob_inbounds.ll`: a `BadInbounds` position on Vellvm's run, the rule-6 witness of
`InboundsInObject4`

`docs/hypotheses/ubfree/gep_oob_inbounds.ll` (D-0007 kind) is
`%p = alloca [2 x i32], align 4; %q = getelementptr inbounds i32, ptr %p, i64 5; ret i32 0`.
It is in F4 (`inF4_gep`, kernel). D-0007.ll itself is not in F4. Vellvm's `vellvm -i` gives
`i32 0`.

From `@main`'s real entry (`BadLogGlobalsReach.reach4_main0_entry`), the `alloca` is a
`VStep4` step. Vellvm logs the allocation with `Store_size [2 x i32] = 8` bytes. At the next
position, the `inbounds` gep steps `5 · 4 = 20` bytes from offset 0, past the 8-byte object. So
`gepInObject` fails, and the position is `BadInboundsLog` (over `withLogG`): `gep_reach_bad`.
Hence `¬ InboundsInObject4` on a real F4 program (`not_inboundsInObject4_gep`). LLVM2Lean makes
the gep poison and Vellvm does not. Standard axioms only.
-/

namespace Equiv.Whole.InboundsReach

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
open Equiv.Whole.RunHypF3Reach (alloca_step alloca_al)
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
@[local simp] theorem t2d_Array (env) (sz t) :
    typ_to_dtyp env (TYPE_Array sz t) = DTYPE_Array false sz (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def gepP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/gep_oob_inbounds.v.ast"
def gepV : VProg := vellvm_prog% "docs/hypotheses/ubfree/gep_oob_inbounds.v.ast"
def gepM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/gep_oob_inbounds.ll"

/-- **gep_oob_inbounds.ll is in F4**, by the kernel. -/
theorem inF4_gep : Equiv.Fragment.InF4 gepP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_gep : lower gepP = gepV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [gepP, gepV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 100000 in
theorem modF4_gep : Equiv.Ops.MemInvInitF4.ModF4 (lower gepP) gepM where
  globals := by rw [lower_gep]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_gep]; decide +kernel
  nodup := by rw [lower_gep]; decide +kernel
  noKernel := by decide +kernel

abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev arrT : dtyp := DTYPE_Array false 2 i32
abbrev pId : raw_id := Name (string% "p")
abbrev qId : raw_id := Name (string% "q")
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev five : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil)))
/-- `%p = alloca [2 x i32], align 4`. -/
abbrev allocaI : instr_id × instr dtyp := (IId pId, INSTR_Alloca arrT [al4])
/-- `%q = getelementptr inbounds i32, ptr %p, i64 5`. -/
abbrev gepI : instr_id × instr dtyp :=
  (IId qId, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i32
    (ptrT, EXP_Ident (ID_Local pId)) [(i64, five)]))

def gepDf : definition dtyp (cfg dtyp) := gepV.m_definitions[0]!
def gepB0 : block dtyp := (blks (df_instrs gepDf))[0]!
set_option maxRecDepth 10000 in
theorem gepdefs : gepV.m_definitions = [gepDf] := by unfold gepDf gepV; rfl
set_option maxRecDepth 10000 in
theorem gep_code : ∃ mdA mdG c, gepB0.blk_code = (allocaI, mdA) :: (gepI, mdG) :: c :=
  ⟨_, _, _, rfl⟩

theorem ss_arr : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT).toNat = 8 := by
  decide +kernel

/-! ## `i64 5` and its `gep_steps` -/

def dv5 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
      (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil))) with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def isRet5 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false
theorem five_ret : isRet5 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
    (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil)))) = true := by
  decide +kernel
theorem atom_five (l : _) : atomVal l (some i64) five = some dv5 := by
  have h := five_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
      (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil))) with
      | raise_ret v => some v
      | _ => none) = some dv5
  unfold dv5
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 _ = r
  cases r <;> simp [isRet5]

theorem steps_ok : RunHypF3Examples.stepsOk (Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv5]) = true := by
  decide +kernel

/-- LLVM2Lean's object check fails: 20 bytes from offset 0 leave the 8-byte object. -/
theorem gep_out : gepInObject false ([dv5].all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
    0 8 (RunHypF3Examples.stepsOf (Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv5])) = false := by
  decide +kernel

/-! ## The `BadInbounds` position -/

set_option maxRecDepth 100000 in
/-- **gep_oob_inbounds.ll reaches a `BadInbounds` position on Vellvm's run**: after the `alloca`,
the head is the `inbounds` gep 20 bytes into the 8-byte `%p`. -/
theorem gep_reach_bad : ∃ F x, Reach4 gepP F x ∧ BadInbounds F (withLogG (lower gepP) x) := by
  obtain ⟨mdA, mdG, c, hcode⟩ := gep_code
  obtain ⟨F, x, hR, hx, -, -⟩ := BadLogGlobalsReach.reach4_main0_entry gepP gepM gepDf gepB0 modF4_gep
    (by rw [lower_gep]; decide +kernel) (by rw [lower_gep]; decide +kernel)
    (by rw [lower_gep]; decide +kernel) (by rw [lower_gep]; decide +kernel)
    (by rw [lower_gep, gepdefs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold gepDf gepV; rfl) (by unfold gepDf gepV; rfl)
    (by unfold gepB0 gepDf gepV; rfl)
  have hxc : x.top.code = (allocaI, mdA) :: (gepI, mdG) :: c := hx.trans hcode
  -- the alloca
  have hAl := alloca_al arrT 4 x.st.1 rfl
  generalize next_key_with_alignment _ _ = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes arrT))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, x.st.2) (Maps.add pId pv (locals x.st))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT, declAlign arrT [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have hrunA : RunsTo F (denote_instr (allocaI, mdA) x.top.va) x.st () s1 :=
    alloca_step F pId arrT [al4] mdA x.top.va rfl x.st σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := lower gepP) (F := F) x.top _ _ x.callers x.st s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  have hn0 : GlueF4.NoLibHead (lower gepP) ⟨x.top, x.callers, x.st, x.log⟩ := by
    intro i c' h
    have h' : x.top.code = i :: c' := h
    rw [hxc] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by rw [lower_gep]; with_unfolding_all rfl⟩
  let x1 : VPos := ⟨{ x.top with code := (gepI, mdG) :: c }, x.callers, s1, log1⟩
  have hR1 : Reach4 gepP F x1 := hR.steps (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.refl _))
  have hle : (withLogG (lower gepP) x1).log aid = some le := by
    show (log1 aid).or _ = _; simp [log1]
  refine ⟨F, x1, hR1, Or.inl ⟨qId, _, i32, ptrT, EXP_Ident (ID_Local pId), _, mdG, c, pv, [dv5], addr,
    aid, le, _, rfl, rfl, ?_, rfl, hle, rfl, ?_, RunHypF3Examples.eq_stepsOf steps_ok, ?_⟩⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv hlp
  · intro ie w hm
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (atom_five _)
  · show gepInObject false _ (addr.toInt - addr.toInt) (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT).toNat _ = false
    rw [Int.sub_self, ss_arr]; exact gep_out

/-- **Mutation** (rule 6): `gep_oob_inbounds.ll`, a real F4 program, violates `InboundsInObject4`. -/
theorem not_inboundsInObject4_gep : ¬ UBFreeF4.InboundsInObject4 gepP := fun h =>
  let ⟨F, x, hR, hB⟩ := gep_reach_bad
  h F x hR hB

end Equiv.Whole.InboundsReach
