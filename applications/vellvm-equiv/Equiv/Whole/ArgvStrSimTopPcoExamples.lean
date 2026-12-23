import Equiv.Whole.ArgvStrSimTopExamples
import Equiv.Whole.F6CorpusRun

/-!
# Rule 6 for `ArgvStrSimTop` on a program with calls

`ArgvStrSimTopExamples` checks the headline's conclusion on `mainargs.ll`, which makes no call. This
file checks it on `docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll`, whose `@main(i32, ptr)` stores
`argc` into an `alloca` `%x`, calls `@put(%slot, %x)` (a store into the caller's `%slot`) and
`%v = @get(%slot)` (two loads), and returns `%v`. So the run goes through a call of a defined
function, its return to the caller, and a call with a returned value (cases 3 to 6 of `ChainF6`).

**Per-program premises.**
* `inF6_pco`, `lower_pco`, `corrP_pco`: `InF6` and `CorrP`, by kernel evaluation.
* `obs_pco`: Vellvm's observation is `ret i32 1` (`argc`), by `vstep`.
* `mainIdx_pco`, `fn_pco`: `@main` is function 2, of type `i32 (i32, ptr)`, so `startL` is
  `argcArgsL file` (`Glue.startL_argv`).
* `RunHypF6 pcoP` is not proved yet; the instance takes it as the named hypothesis `hR`.

**Instance**: `noArgc_pco_x`. From `StrLinkVStmt`, `StrKeepStmt`, `StrNewStmt`, and `hR`, at the
file name `"x"`, LLVM2Lean's run at the real oracle `oracleOf6 pcoP pcoM "x"` agrees with `pcoObs`.
`not_argcFileOk_pco_x`: the name is outside `equiv_F6F_stmt`.
`agree_pco_x_oM` evaluates LLVM2Lean's run at the stand-in oracle `ArgvStrSimExamples.oM`
(`ret i32 1`) and checks the agreement there.

**Mutation (L ≠ V)**: `not_agree_pcoMut_x`. `ptr_callee_out_mut.ll` is `ptr_callee_out.ll` with
`@put` given a second `alloca` `%y` holding `0` instead of `%x`. LLVM2Lean's run on it returns `0`
(`run_pcoMut_x`, at `oM`), which does not agree with `pcoObs`: a call that passes the wrong pointer
breaks the conclusion's agreement.
-/

set_option autoImplicit false

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.IPtrInfinite Vellvm.Semantics.TopLevel
open Vellvm.Syntax.RawIdMaps Vellvm.Numeric Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal
open Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
open Equiv.Whole.F6Corpus (m2d_ptr)
attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer
  ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void
set_option linter.unusedSimpArgs false

namespace Equiv.Whole.ArgvStrSimTopPcoExamples

open LLVM2Lean.IR (Module Val)
open Equiv.Whole.ArgvStrSimExamples (fileOk_x oM obsL_of_quietRet)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 RunHypF6)
open Equiv.Whole (runL RetRel)
open Equiv (ObsL Agree)
open Equiv.Bridge (PtrMap)

/-- `ptr_callee_out.ll`, Vellvm's parse. -/
def pcoP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"
/-- `ptr_callee_out.ll`, lowered by Vellvm. -/
def pcoV : VProg := vellvm_prog% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"
/-- `ptr_callee_out.ll`, LLVM2Lean's module. -/
def pcoM : Module := ll_file% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll"
/-- The mutant `ptr_callee_out_mut.ll`: `@put` gets a slot holding `0` in place of `argc`'s. -/
def pcoMutM : Module :=
  ll_file% "docs/hypotheses/argc-drop-ltap/ptr_callee_out_mut.ll"
/-- Vellvm's observation of `ptr_callee_out.ll`: `ret i32 1` (`argc`). -/
def pcoObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

/-- `ptr_callee_out.ll` is in F6. -/
theorem inF6_pco : Equiv.Fragment.InF6 pcoP := by decide +kernel

set_option maxRecDepth 10000 in
/-- Vellvm's lowering of `pcoP` is `pcoV`. -/
theorem lower_pco : lower pcoP = pcoV := by
  have h0 : rid_lookup (Name (string% "put")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  have h1 : rid_lookup (Name (string% "get")) (callee_attrs pcoP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "main")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs pcoP = C at h0 h1 h2 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2
  simp [h0, h1, h2, pcoP, pcoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, ft_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs, Function.comp, rid_lookup, RM.find,
    List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil,
    List.filter_cons]

/-- `CorrP` for `ptr_callee_out.ll`. -/
theorem corrP_pco : CorrP pcoP pcoM :=
  ⟨lower_pco ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's observation of `ptr_callee_out.ll` is `pcoObs`. -/
theorem obs_pco : ObsV (runV pcoP) pcoObs := by
  unfold runV pcoObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [pcoP] []))) = pcoV
      from lower_pco, pcoV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq,
    ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle
        (link PREDEFINED_FUNCTIONS (link_all [pcoP] []))) = pcoV from lower_pco, pcoV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq,
    ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self,
    and_true]

/-- `@main` is function 2 of `pcoM`. -/
theorem mainIdx_pco : Equiv.Whole.mainIdx pcoM = some 2 := by decide +kernel

/-- `@main` has type `i32 (i32, ptr)`. -/
theorem fn_pco : ∃ fn, pcoM.funcs[2]? = some fn ∧
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (pcoM.funcs[2]?.map (·.ty)) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by
    decide +kernel
  revert h
  cases pcoM.funcs[2]? with
  | none => intro h; cases h
  | some fn => intro h; exact ⟨fn, rfl, Option.some.inj h⟩

/-- **Instance**: on `ptr_callee_out.ll` and the file name `"x"`, the rows and `RunHypF6 pcoP` give
the agreement of LLVM2Lean's run at `oracleOf6` with Vellvm's observation `pcoObs`. -/
theorem noArgc_pco_x (hV : StrLinkVStmt) (hK : StrKeepStmt) (hN : StrNewStmt)
    (hR : RunHypF6 pcoP) (ι : PtrMap) :
    Agree (RetRel ι) pcoObs (ObsL (runL pcoM 2 (argcArgsL "x") (oracleOf6 pcoP pcoM "x"))) := by
  obtain ⟨f, args, hs, oV, hO, hA⟩ := equiv_F6F_noArgc_of_rows' hV hK hN ι pcoP pcoM
    "x" inF6_pco corrP_pco fileOk_x hR
  obtain ⟨fn, hf, hty⟩ := fn_pco
  rw [Equiv.Whole.Glue.startL_argv mainIdx_pco hf hty] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [Equiv.ObsV.unique obs_pco hO]
  exact hA

/-- The name `"x"` at `ptr_callee_out.ll` is outside `equiv_F6F_stmt`: `ArgcFileOk` fails. -/
theorem not_argcFileOk_pco_x : ¬ Equiv.Whole.GlueF3.ArgcFileOk pcoM "x" := by
  obtain ⟨fn, hf, hty⟩ := fn_pco
  exact Equiv.Whole.GlueF3.not_argcFileOk_x mainIdx_pco hf hty

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of `ptr_callee_out.ll` on `"x"` at `oM` returns `i32 1`. -/
theorem run_pco_x : Equiv.Whole.E3Examples.quietRet (LLVM2Lean.IR.Exec.run {} pcoM
    (Equiv.Sim.L.mainSetupL pcoM 2 "x") oM (fun _ _ _ => ()) 1000 ()) =
      some (.int 32 (.val 1)) := by decide +kernel

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of the mutant on `"x"` at `oM` returns `i32 0`. -/
theorem run_pcoMut_x : Equiv.Whole.E3Examples.quietRet (LLVM2Lean.IR.Exec.run {} pcoMutM
    (Equiv.Sim.L.mainSetupL pcoMutM 2 "x") oM (fun _ _ _ => ()) 1000 ()) =
      some (.int 32 (.val 0)) := by decide +kernel

/-- At the stand-in oracle `oM`, LLVM2Lean's run of `ptr_callee_out.ll` on `"x"` agrees with
`pcoObs`, with no row assumed. -/
theorem agree_pco_x_oM (ι : PtrMap) :
    Agree (RetRel ι) pcoObs (ObsL (runL pcoM 2 (argcArgsL "x") oM)) := by
  rw [obsL_of_quietRet run_pco_x]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Integers.repr 32 1)⟩

/-- **Mutation (L ≠ V)**: LLVM2Lean's run of the mutant `ptr_callee_out_mut.ll` (`ret i32 0`) does
not agree with `ptr_callee_out.ll`'s Vellvm observation `pcoObs` (`ret i32 1`). -/
theorem not_agree_pcoMut_x (ι : PtrMap) :
    ¬ Agree (RetRel ι) pcoObs (ObsL (runL pcoMutM 2 (argcArgsL "x") oM)) := by
  rw [obsL_of_quietRet run_pcoMut_x]
  intro h
  have := Equiv.Sim.CodeSim.valRel_unique_scalar (.inl ⟨_, rfl⟩) h.2
    (Equiv.Bridge.ValRel.int (ι := ι) 32 (Integers.repr 32 1))
  revert this
  decide

end Equiv.Whole.ArgvStrSimTopPcoExamples
