import Equiv.Whole.F6Mutations
import Equiv.Whole.F6CorpusRun

/-!
# Two `RunHypF6` failures the F6 premise taps miss

Both programs are in F6 and pass every tap of the F6 premises, but `RunHypF6` fails on each,
at a position of Vellvm's run (`Reach6`):

* **`sir_wide.ll`** (`%q = getelementptr i8, ptr null, i64 -1`; `ptrtoint ptr %q to i128`; the high
  half): Vellvm's address of `%q` is `-1`, outside `[0, 2^64)`, so the wide `ptrtoint` is
  `BadPtrIntRange` (`F6.lean:340`), StoreInRange's `ptrtoint` arm (clause 2). Hence
  `¬ StoreInRange` and `¬ RunHypF6` (`sir_wide_reach_bad`, `not_storeInRange_sir_wide`,
  `not_runHypF6_sir_wide`).
* **`inbw.ll`** (`%q = inttoptr i64 4096 to ptr`; `getelementptr inbounds i8, ptr %q, i64 8`): the
  base is the wildcard `(4096, none)`, nonzero, and the index is not zero, so the gep is
  `BadInboundsWild` (`F6.lean:623`, clause 7). Hence `¬ NoInboundsWild` and `¬ RunHypF6`
  (`inbw_reach_bad`, `not_noInboundsWild_inbw`, `not_runHypF6_inbw`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6TapAuditWitness

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

set_option autoImplicit false
set_option linter.unusedSimpArgs false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev i64T : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev i8T : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev qId : raw_id := Name (string% "q")
abbrev gId : raw_id := Name (string% "g")
abbrev aId : raw_id := Name (string% "a")

/-! ## `sir_wide.ll` -/

def sir_wideP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f6-tap-audit/sir_wide.v.ast"
def sir_wideV : VProg := vellvm_prog% "docs/hypotheses/f6-tap-audit/sir_wide.v.ast"
def sir_wideM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f6-tap-audit/sir_wide.ll"
theorem inF6_sir_wide : Equiv.Fragment.InF6 sir_wideP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_sir_wide : lower sir_wideP = sir_wideV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [sir_wideP, sir_wideV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_sir_wide : CorrP sir_wideP sir_wideM :=
  ⟨lower_sir_wide ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_sir_wide : startL sir_wideM "sir_wide.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sir_wideM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 100000 in
theorem modF4_sw : Equiv.Ops.MemInvInitF4.ModF4 (lower sir_wideP) sir_wideM where
  globals := by rw [lower_sir_wide]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_sir_wide]; decide +kernel
  nodup := by rw [lower_sir_wide]; decide +kernel
  noKernel := by decide +kernel

def swDf : definition dtyp (cfg dtyp) := sir_wideV.m_definitions[0]!
def swB0 : block dtyp := (blks (df_instrs swDf))[0]!

/-- `-1`, the gep's index. -/
abbrev cm1 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D1 Decimal.Nil)))
def dvm1 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Neg (Decimal.D1 Decimal.Nil))))))
theorem atom_cm1 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64T) cm1 = some dvm1 := rfl

/-- `getelementptr i8, ptr null, i64 -1`. -/
abbrev gepNull : instr dtyp :=
  INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) i8T (ptrT, EXP_Null) [(i64T, cm1)])
/-- `ptrtoint ptr %q to i128`. -/
abbrev p2i128 : instr dtyp :=
  INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local qId)) (DTYPE_Base (DTYPE_I 128)))

set_option maxRecDepth 10000 in
theorem sw_facts : sir_wideV.m_definitions = [swDf] ∧ sir_wideV.m_globals = [] ∧
    RM.find (init (df_instrs swDf)) (ocfg_map (blks (df_instrs swDf))) = some swB0 ∧
    df_args swDf = [] ∧
    ∃ md1 md2 c, swB0.blk_code = ((IId qId, gepNull), md1) :: ((IId aId, p2i128), md2) :: c :=
  ⟨by unfold swDf sir_wideV; rfl, rfl, rfl, by unfold swDf sir_wideV; rfl, _, _, _, rfl⟩

/-- Vellvm's `null` gep by `-1` is the pointer `(-1, nil_prov)`, checked by the kernel. -/
def isM1 : EOU dvalue → Bool
  | raise_ret (DVALUE_Base (DVALUE_Pointer (a, _))) => a.toInt == -1
  | _ => false

open Vellvm.Semantics.Operations.Gep (eval_gep) in
theorem gepNull_chk : isM1 (eval_gep (mk_gep_flags false false false) i8T
    (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) [dvm1]) = true := by
  decide +kernel

open Vellvm.Semantics.Operations.Gep (eval_gep) in
theorem gepNull_val : ∃ a pr, eval_gep (mk_gep_flags false false false) i8T
    (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) [dvm1] =
      raise_ret (DVALUE_Base (DVALUE_Pointer (a, pr))) ∧ a.toInt = -1 := by
  have h := gepNull_chk
  revert h
  generalize eval_gep (mk_gep_flags false false false) i8T
    (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) [dvm1] = r
  intro h
  match r, h with
  | raise_ret (DVALUE_Base (DVALUE_Pointer (a, pr))), h =>
    simp only [isM1, beq_iff_eq] at h
    exact ⟨a, pr, rfl, h⟩

/-- The `null` gep's step. -/
theorem gepNull_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) :
    ∃ a pr, a.toInt = -1 ∧
      RunsTo F (denote_instr ((IId qId, gepNull), md) va) s ()
        (withLocals s (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a, pr))) (locals s))) := by
  obtain ⟨a, pr, hg, ha⟩ := gepNull_val
  refine ⟨a, pr, ha, ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind,
    Equiv.Sim.InstrF3.denote_exp'_null, bind_ret_l]
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_cm1 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

set_option maxRecDepth 100000 in
/-- **`sir_wide.ll`** (rule 6, StoreInRange's `ptrtoint` arm): on Vellvm's run, `%q = gep null, -1`
is the address `-1`, and the next head `ptrtoint ptr %q to i128` is `BadPtrIntRange`. -/
theorem sir_wide_reach_bad : ∃ F x, Reach6 sir_wideP F x ∧ BadPtrIntRange F x := by
  obtain ⟨hdf, hgl, hfind, hargs, md1, md2, c, hcode⟩ := sw_facts
  obtain ⟨F, x, hR, hx, -⟩ := F6Mutations.reach6_main0_entry sir_wideP sir_wideM swDf swB0
    modF4_sw (by rw [lower_sir_wide]; decide +kernel) (by rw [lower_sir_wide]; decide +kernel)
    (by rw [lower_sir_wide, hgl]; decide) (by rw [lower_sir_wide, hgl]; decide)
    (by rw [lower_sir_wide, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold swDf sir_wideV; rfl) hargs hfind
  let cP : code dtyp := ((IId aId, p2i128), md2) :: c
  obtain ⟨a, pr, ha, hrun⟩ := gepNull_step F md1 x.top.va x.st
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (a, pr))
  let s1 := withLocals x.st (Maps.add qId pv (locals x.st))
  have st1 := F6Mutations.vstep6_instr (q := lower sir_wideP) x.top _ cP x.callers x.st s1 x.log x.log
    (by rw [hx, hcode]) rfl hrun rfl ⟨rfl, rfl⟩ rfl
  have hR1 : Reach6 sir_wideP F ⟨{ x.top with code := cP }, x.callers, s1, x.log⟩ :=
    F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  refine ⟨F, _, hR1, IId aId, ptrT, EXP_Ident (ID_Local qId), 128, md2, c, (a, pr), rfl, by decide, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  · intro ⟨h, _⟩
    dsimp only at h
    omega

/-- **`sir_wide.ll` fails `StoreInRange`** (its `ptrtoint` arm, clause 2). -/
theorem not_storeInRange_sir_wide : ¬ StoreInRange sir_wideP := fun h =>
  let ⟨F, x, hR, hB⟩ := sir_wide_reach_bad
  (h F x hR).2 hB

/-- `RunHypF6` fails on `sir_wide.ll` through clause 2. -/
theorem not_runHypF6_sir_wide : ¬ RunHypF6 sir_wideP := fun h => not_storeInRange_sir_wide h.2.2.1

/-! ## `inbw.ll` -/

def inbwP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f6-tap-audit/inbw.v.ast"
def inbwV : VProg := vellvm_prog% "docs/hypotheses/f6-tap-audit/inbw.v.ast"
def inbwM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f6-tap-audit/inbw.ll"
theorem inF6_inbw : Equiv.Fragment.InF6 inbwP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_inbw : lower inbwP = inbwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [inbwP, inbwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_inbw : CorrP inbwP inbwM :=
  ⟨lower_inbw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_inbw : startL inbwM "inbw.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := inbwM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 100000 in
theorem modF4_inbw : Equiv.Ops.MemInvInitF4.ModF4 (lower inbwP) inbwM where
  globals := by rw [lower_inbw]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_inbw]; decide +kernel
  nodup := by rw [lower_inbw]; decide +kernel
  noKernel := by decide +kernel

def ibDf : definition dtyp (cfg dtyp) := inbwV.m_definitions[0]!
def ibB0 : block dtyp := (blks (df_instrs ibDf))[0]!

/-- `getelementptr inbounds i8, ptr %q, i64 8`. -/
abbrev inbGep : exp dtyp :=
  OP_GetElementPtr (mk_gep_flags true false false) i8T (ptrT, EXP_Ident (ID_Local qId)) [(i64T, F6Mutations.c8)]

set_option maxRecDepth 10000 in
theorem ib_facts : inbwV.m_definitions = [ibDf] ∧ inbwV.m_globals = [] ∧
    RM.find (init (df_instrs ibDf)) (ocfg_map (blks (df_instrs ibDf))) = some ibB0 ∧
    df_args ibDf = [] ∧
    ∃ e md1 md2 c, ibB0.blk_code =
      ((IId qId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T e ptrT)), md1) ::
      ((IId gId, INSTR_Op inbGep), md2) :: c ∧
      ∃ i, (∀ l, atomVal l (some i64T) e = some (DVALUE_Base (DVALUE_I 64 i))) ∧
        dvalue_base_int_unsigned (DVALUE_I 64 i) = 4096 :=
  ⟨by unfold ibDf inbwV; rfl, rfl, rfl, by unfold ibDf inbwV; rfl, _, _, _, _, rfl, _, fun _ => rfl,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **`inbw.ll`** (rule 6, clause 7): on Vellvm's run, `%q = inttoptr i64 4096` is the wildcard
pointer `(4096, none)`, and the next head, `getelementptr inbounds i8, ptr %q, i64 8`, is
`BadInboundsWild`. -/
theorem inbw_reach_bad : ∃ F x, Reach6 inbwP F x ∧ BadInboundsWild F x := by
  obtain ⟨hdf, hgl, hfind, hargs, e, md1, md2, c, hcode, i, hi, h4096⟩ := ib_facts
  obtain ⟨F, x, hR, hx, -⟩ := F6Mutations.reach6_main0_entry inbwP inbwM ibDf ibB0
    modF4_inbw (by rw [lower_inbw]; decide +kernel) (by rw [lower_inbw]; decide +kernel)
    (by rw [lower_inbw, hgl]; decide) (by rw [lower_inbw, hgl]; decide)
    (by rw [lower_inbw, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ibDf inbwV; rfl) hargs hfind
  let cG : code dtyp := ((IId gId, INSTR_Op inbGep), md2) :: c
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none))
  let s1 := withLocals x.st (Maps.add qId pw (locals x.st))
  have st1 := F6Mutations.vstep6_instr (q := lower inbwP) x.top _ cG x.callers x.st s1 x.log x.log
    (by rw [hx, hcode]) rfl (F6Mutations.inttoptr_step F qId e md1 x.top.va x.st i (hi _)) rfl ⟨rfl, rfl⟩ rfl
  have hR1 : Reach6 inbwP F ⟨{ x.top with code := cG }, x.callers, s1, x.log⟩ :=
    F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  have hok : RunHypF3Examples.stepsOk (Vellvm.Semantics.Operations.Gep.gep_steps i8T [F6Mutations.dv8]) = true := by
    decide +kernel
  refine ⟨F, _, hR1, gId, _, i8T, ptrT, EXP_Ident (ID_Local qId), _, md2, c,
    dvalue_base_int_unsigned (DVALUE_I 64 i), [F6Mutations.dv8], _, rfl, rfl, ?_, ?_, rfl, ?_,
    RunHypF3Examples.eq_stepsOf hok, by decide +kernel⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  · rw [h4096]; decide
  · intro ie w hm
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (F6Mutations.atom_c8 _)

/-- **`inbw.ll` fails `NoInboundsWild`** (clause 7). -/
theorem not_noInboundsWild_inbw : ¬ NoInboundsWild inbwP := fun h =>
  let ⟨F, x, hR, hB⟩ := inbw_reach_bad
  h F x hR hB

/-- `RunHypF6` fails on `inbw.ll` through clause 7. -/
theorem not_runHypF6_inbw : ¬ RunHypF6 inbwP := fun h => not_noInboundsWild_inbw h.2.2.2.2.2.2.2

/-! ## Vellvm's observations (`vellvm -i` in the probes' `.vellvm-i.json`) -/

/-- `inbw.ll`: Vellvm returns `i32 1` (`4096 + 8 = 4104`). -/
def inbwObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_inbw : ObsV (runV inbwP) inbwObs := by
  unfold runV inbwObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [inbwP] []))) = inbwV from lower_inbw, inbwV, vagg,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- `sir_wide.ll`: Vellvm returns `i32 4294967295` (the high half of the address `-1` as an `i128`). -/
def sir_wideObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4294967295)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_sir_wide : ObsV (runV sir_wideP) sir_wideObs := by
  unfold runV sir_wideObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sir_wideP] []))) = sir_wideV from lower_sir_wide, sir_wideV, vagg,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end Equiv.Whole.F6TapAuditWitness
