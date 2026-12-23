import Equiv.Differences.Vellvm.D0035IsqrtO2nv
import Equiv.Differences.D0035Corpus
import Equiv.Ops.GInitF4Dec
import Equiv.Ops.MainEntryF4Main
import Equiv.Sim.VNoundefCall
import Equiv.Corr.FragmentF2
import Equiv.Sim.VMem
import Equiv.Whole.CallGlue
open ITree Vellvm.Numeric Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Attributes Vellvm.Semantics.TopLevel Vellvm.Utils.IntMaps Equiv.Sim Equiv.Sim.VInstr
open Equiv.Corr

/-!
# D-0035, `isqrt_newton_osc.O2nv`, Vellvm side: the whole run diverges

`D0035IsqrtO2nv` proves that a call `@isqrt(3)` spins (`isqrt_callSpins`). This file closes the run:

* `corr_isqrtO2nv`: the corpus dump `P` corresponds to the program `D0035Corpus.isqrtO2nv`.
* `lowerP`: `lower P = prog`, so `runV P` runs the `vellvm_prog%` term `D0035IsqrtO2nv` reasons about.
* `obs_isqrtO2nv`: `ObsV (runV P) (.div …)`. Entry is `interpreter_main_entry_F4` (`@.str`'s `GInit`,
  `@main(1, argv)`); `@main`'s `entry` computes `%add = argc + 2 = 3` (`VRun_instr_op`), then calls
  `@isqrt(3)` (`VNoundefCall.VRun_call_to_event_nu`), which spins; `obs_main_spins` /
  `callSpins_of_body` / `bodySpins_of_call` lift this to the run.
* `not_fin_isqrtO2nv`: hence no finite observation (`ObsV.unique`), in particular not LLVM2Lean's
  "UB: mustprogress silent cycle" (`D0035Corpus`).

Rule 6: `obs_isqrtO2nv` is itself an instance on the real corpus program. The mutation is
`eval_add_argc2` (at `argc = 2`, `%add = 4`) with `D0035IsqrtO2nv.mutation_n4_exits` (`isqrt(4)`'s loop
exits), so the argument value `3` computed here (`hop`) is load-bearing.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035IsqrtO2nvRun
open Equiv.Differences.Vellvm.D0035IsqrtO2nv
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false

/-- `isqrt_newton_osc.O2nv`'s `@main`. -/
def dfM : definition dtyp (cfg dtyp) := prog.m_definitions[1]!

theorem dfM_mem : dfM ∈ prog.m_definitions := by
  have h : 1 < prog.m_definitions.length := by decide +kernel
  have : dfM = prog.m_definitions[1] := by
    unfold dfM; exact getElem!_pos prog.m_definitions 1 h
  rw [this]; exact List.getElem_mem h

theorem dfI_mem : dfI ∈ prog.m_definitions := by
  have h : 0 < prog.m_definitions.length := by decide +kernel
  have : dfI = prog.m_definitions[0] := by
    unfold dfI; exact getElem!_pos prog.m_definitions 0 h
  rw [this]; exact List.getElem_mem h

theorem dfM_name : dc_name (df_prototype dfM) = Name (string.ofString "main") := by decide +kernel
theorem dfI_name : dc_name (df_prototype dfI) = Name (string.ofString "isqrt") := by decide +kernel
theorem dfM_args : df_args dfM = [nm "argc", nm "argv"] := by decide +kernel

/-- `@main`'s entry block. -/
def b0 : block dtyp := (df_instrs dfM).blks[0]!
def i0 := (blk_code b0)[0]!
def i1 := (blk_code b0)[1]!

set_option maxRecDepth 10000 in
theorem b0_find : RM.find (init (df_instrs dfM)) (ocfg_map (blks (df_instrs dfM))) = some b0 := rfl
theorem b0_phis : blk_phis b0 = [] := by decide +kernel
set_option maxRecDepth 10000 in
theorem b0_code : blk_code b0 = i0 :: i1 :: (blk_code b0).drop 2 := rfl
theorem i0_eq : i0.1 = (IId (nm "add"), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
    (EXP_Ident (ID_Local (nm "argc"))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))))) := by
  with_unfolding_all rfl

theorem corr_isqrtO2nv : Corr prog Equiv.Differences.D0035Corpus.isqrtO2nv := corr?_sound (by decide +kernel)

/-- `@.str`'s `GInit` at `iniOf` (`ginit_iniOf`; its initialiser is an F2 atom at a byte type). -/
theorem isqrt_hgi : ∀ g ∈ prog.m_globals,
    Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 := by
  have hr := (corr_isqrtO2nv.choose_spec).globals
  refine Equiv.Ops.GInitF4.ginit_iniOf (gl := []) hr ?_
  intro g hg
  have hall : prog.m_globals.all (fun g => (match g.g_exp with | some e => atomD2 e | none => true)
      && Equiv.Ops.LayoutMemTy.byteTy g.g_typ) = true := by decide +kernel
  have h := List.all_eq_true.1 hall g hg
  simp only [Bool.and_eq_true] at h
  refine .inl ⟨fun e he => ?_, h.2⟩
  have h1 := h.1; rw [he] at h1; exact h1

section Lower
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs

/-- `isqrt_newton_osc.O2nv`, the dump `lower` reads. -/
def P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O2nv.ll.v.ast"
set_option maxRecDepth 10000 in
/-- `@isqrt`'s callee attributes (`range(i32 0, -2147483648)` return, `noundef` parameter). -/
theorem hI : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "isqrt")) (callee_attrs P) = some ([PARAMATTR_Range (TYPE_I 32) (.IntDecimal (.Pos (.D0 .Nil))) (.IntDecimal (.Neg (.D2 (.D1 (.D4 (.D7 (.D4 (.D8 (.D3 (.D6 (.D4 (.D8 .Nil))))))))))))], [[PARAMATTR_Noundef]]) := rfl
set_option maxRecDepth 10000 in
/-- `printf`'s callee attributes. -/
theorem hP : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "printf")) (callee_attrs P) = some ([PARAMATTR_Noundef], [[PARAMATTR_Noundef, PARAMATTR_Readonly, PARAMATTR_Captures ([], [])]]) := rfl
/-- A function type lowers to a pointer. -/
theorem tF (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = .DTYPE_Base .DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
set_option pp.deepTerms false in
set_option pp.deepTerms.threshold 8 in
/-- **`lower P` is `prog`**: the dump `runV` reads lowers to the `vellvm_prog%` term `D0035IsqrtO2nv` proves
`isqrt_callSpins` about. -/
theorem lowerP : lower P = prog := by
  have hI := hI; have hP := hP
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs P = C at hI hP ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at hI hP
  simp [hI, hP, P, prog, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons, Equiv.Corr.typ_to_dtyp_I, Equiv.Corr.typ_to_dtyp_Pointer, Equiv.Corr.typ_to_dtyp_Array, tF, Vellvm.Utils.IntMaps.lookup, Vellvm.Utils.IntMaps.add, Vellvm.Utils.IntMaps.IM.find, Vellvm.Utils.IntMaps.IM.add, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Equiv.Sim.TreeMap_getElem?_empty, Vellvm.Utils.IntMaps.empty, Vellvm.Utils.IntMaps.IM.empty, Vellvm.Utils.IntMaps.IM.cmp, Vellvm.Syntax.RawIdMaps.RM.add]
  and_intros
  all_goals (try (with_unfolding_all rfl))
  all_goals (try (refine ⟨_, _, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl))
  all_goals (try (simp only [merge_arg_attrs]; with_unfolding_all rfl))

end Lower

/-- `@main`'s call's arguments and annotations. -/
def argsC : List ((dtyp × exp dtyp) × List param_attr) := match i1.1.2 with
  | INSTR_Call _ a _ _ => a
  | _ => []
def annsC : List (annotation dtyp) := match i1.1.2 with
  | INSTR_Call _ _ a _ => a
  | _ => []

theorem i1_eq : i1.1 = (IId (nm "call"), INSTR_Call (DTYPE_Base (DTYPE_I 32),
    EXP_Ident (ID_Global (Name (string.ofString "isqrt")))) argsC annsC []) := by
  with_unfolding_all rfl
theorem argsC_eq : argsC = [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (nm "add"))),
    [PARAMATTR_Noundef, PARAMATTR_Noundef])] := by with_unfolding_all rfl

/-- `%add = argc + 2` at `argc = 1`. -/
def opAdd : exp dtyp := OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
    (EXP_Ident (ID_Local (nm "argc"))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))

theorem eval_add : eval_iop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
    (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1)))
    (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 2))) = raise_ret (i32v 3) := by
  with_unfolding_all rfl

/-- Rule-6 mutation of `eval_add`: at `argc = 2`, `%add` is `4`, the argument whose `@isqrt` loop exits
(`D0035IsqrtO2nv.mutation_n4_exits`). So `argc = 1` (Vellvm's `@main(1, argv)`) is load-bearing. -/
theorem eval_add_argc2 : eval_iop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
    (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 2)))
    (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 2))) = raise_ret (i32v 4) := by
  with_unfolding_all rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`isqrt_newton_osc.O2nv` diverges silently on Vellvm**: `@main(1, argv)` computes
`%add = 1 + 2 = 3` and calls `@isqrt(3)`, whose body spins (`isqrt_callSpins`). -/
theorem obs_isqrtO2nv : ObsV (Equiv.Whole.runV P) (.div fun _ => .ok {}) := by
  have hrv : Equiv.Whole.runV P = interpreter [string.ofString "todo"] (link_all [P] []) :=
    congrArg (fun a => interpreter [a] (link_all [P] [])) (by decide +kernel)
  obtain ⟨F, fv, a, s0, h1, hfv, hchk, -, -, ⟨pa, rfl, -⟩, hnull, hdefs, -⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_main_entry_F4 (link_all [P] []) prog dfM lowerP
      (by decide +kernel) (by decide +kernel)
      (by
        have h : prog.m_definitions.all (fun d =>
          Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) == false) = true := by
          decide +kernel
        intro d hd; simpa using List.all_eq_true.1 h d hd)
      (by
        have h : prog.m_globals.all (fun g => g.g_alias == false) = true := by decide +kernel
        intro g hg; simpa using List.all_eq_true.1 h g hg)
      (by
        have h : prog.m_globals.all (fun g => dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) == false) = true := by
          decide +kernel
        intro g hg; simpa using List.all_eq_true.1 h g hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) isqrt_hgi dfM_mem dfM_name
  rw [hrv]
  refine obs_main_spins _ F _ fv _ s0 h1 ?_
  refine @callSpins_of_body F dfM _ CC_Ccc fv (mainArgs pa) s0 hfv hchk (by decide +kernel)
    (by decide +kernel) (by simp [mainArgs, dvalue_well_defined, dvalue_base_well_defined]) (by rw [dfM_args]; rfl) ?_
  obtain ⟨fvI, hfvI, hlI⟩ := hdefs dfI dfI_mem
  rw [dfI_name] at hfvI
  let S := callSt s0 dfM (mainArgs pa)
  let S' := withLocals S (Maps.add (nm "add") (i32v 3) (locals S))
  refine @bodySpins_of_call _ _ _ (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fvI args3) S'
    (isqrt_callSpins F _ _ fvI S' hlI (Equiv.Whole.CallGlue.check_callee_of_lookup hlI hnull)
      (by decide +kernel)) ?_
  intro O r
  apply Exists.intro
  rw [denote_cfg_map_eq, denote_ocfg_map_some _ _ _ _ b0 b0_find, bind_bind, denote_block_eq,
    bind_bind, b0_phis]
  refine (VRun_phis r _ [] _ S [] rfl).trans ?_
  simp only [addAll, List.foldl_nil, withLocals_locals]
  rw [bind_bind, b0_code, denote_code_cons, bind_bind,
    show i0 = (i0.1, i0.2) from rfl, i0_eq]
  have hop : opVal (locals S) opAdd = some (raise_ret (i32v 3)) := by
    have hl : locals S = Maps.add (nm "argc") (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1)))
        (Maps.add (nm "argv") (DVALUE_Base (DVALUE_Pointer pa)) Maps.empty) := by
      simp [S, locals, callSt, argFrame, dfM_args, mainArgs]
    have h1 : atomVal (locals S) (some (DTYPE_Base (DTYPE_I 32))) (EXP_Ident (ID_Local (nm "argc"))) =
        some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))) := by
      rw [hl]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
    have h2 : atomVal (locals S) (some (DTYPE_Base (DTYPE_I 32))) (EXP_Integer (Number.signed_int.IntDecimal
        (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))) =
        some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 2))) := by
      with_unfolding_all rfl
    simp only [opAdd, opVal, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, eval_add]
  refine (VRun_instr_op r _ opAdd _ _ _ S _ hop).trans ?_
  rw [denote_code_cons, bind_bind, show i1 = (i1.1, i1.2) from rfl, i1_eq]
  refine (Equiv.Sim.VNoundefCall.VRun_call_to_event_nu r _ _ _ argsC annsC _ _ (by decide +kernel) (by rw [argsC_eq]; decide +kernel)
    (by with_unfolding_all rfl) _ S' [i32v 3] fvI (by rw [argsC_eq]; simp only [List.mapM_cons, List.mapM_nil, S', atomVal, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq]; rfl)
    (by simp [i32v, dvalue_well_defined, dvalue_base_well_defined]) hfvI).trans ?_
  exact .refl _

/-- **No finite observation**: `isqrt_newton_osc.O2nv` neither returns nor raises UB on Vellvm. -/
theorem not_fin_isqrtO2nv (o : Out) (e : End dvalue) :
    ¬ ObsV (Equiv.Whole.runV P) (.fin o e) := fun h =>
  nomatch ObsV.unique h obs_isqrtO2nv

end Equiv.Differences.Vellvm.D0035IsqrtO2nvRun
