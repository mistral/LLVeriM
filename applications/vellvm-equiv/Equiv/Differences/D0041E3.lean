import Equiv.Differences.D0041AllOracle
import Equiv.Differences.D0045
import Equiv.Whole.PrefixLockLkPostRet

/-! # D-0041: E3 fails at every oracle (DIFFERENCES.md, D-0041)

`Whole.E3` asks for one oracle at which LLVM2Lean's run agrees with Vellvm's on the harness entries
(`runV`, `startL`/`runL`). On D-0041.ll Vellvm returns `i32 0` (`obs_d41`) and on D-0041-b.ll
`i32 7` (`obs_d41b`). Every LLVM2Lean run is UB (`D0041AllOracle`), and a UB end does not agree
with a return (`not_agree_ret_ub`), so `not_E3` and `not_E3_b` hold for every pointer map.

Rule 6: the control `call_ctl.ll` (`fixtures/d0041`) calls `@f` without accessing
its address. E3 holds on it (`E3_ctl`, `i32 0` on both sides at `Orc.zero`).
-/

namespace Equiv.Differences.D0041E3
open Equiv Equiv.Whole
open Equiv.Bridge (PtrMap)

section V
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Corr Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-- D-0041.ll, Vellvm's parse. -/
def d41P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0041.v.ast"
def d41V : VProg := vellvm_prog% "differences/D-0041.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d41 : lower d41P = d41V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs d41P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d41P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d41P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d41P, d41V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side, on the harness entry `runV`**: the load reads `@f`'s 8-byte slot; `i32 0`. -/
theorem obs_d41 : ObsV (runV d41P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d41P] []))) = d41V from lower_d41, d41V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The control `call_ctl.ll` (`fixtures/d0041`), Vellvm on `runV`: `i32 0`. -/
theorem obs_ctl : ObsV (runV PrefixLockLkPostRet.callCtlP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [PrefixLockLkPostRet.callCtlP] []))) =
    PrefixLockLkPostRet.callCtlV from PrefixLockLkPostRet.lower_callCtl, PrefixLockLkPostRet.callCtlV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- D-0041-b.ll, Vellvm's parse. -/
def d41bP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0041-b.v.ast"
def d41bV : VProg := vellvm_prog% "differences/D-0041-b.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d41b : lower d41bP = d41bV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs d41bP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d41bP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d41bP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d41bP, d41bV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side of D-0041-b, on `runV`**: the store writes `@f`'s slot, and the call still
runs `@f`; `i32 7`. -/
theorem obs_d41b : ObsV (runV d41bP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d41bP] []))) = d41bV from lower_d41b, d41bV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]
end V


section L
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Differences.D0041 (prog progB)

/-- D0041.lean's `prog` and `progB` are the recorded files, as LLVM2Lean parses them. -/
theorem prog_eq_file : prog = ll_file% "differences/D-0041.ll" := rfl
theorem progB_eq_file : progB = ll_file% "differences/D-0041-b.ll" := rfl

/-- A finished LLVM2Lean run that ends in UB does not agree with a Vellvm return. -/
theorem not_agree_ret_ub {ι : PtrMap} {v} {l : List Event} {w : String} {s : St} :
    ¬ Agree (RetRel ι) (.fin {} (.ret v)) (ObsL (.ret l (.error (.ub w), s))) := by
  simp only [ObsL]
  rcases L.events l with ⟨o, _ | sc⟩ <;> simp [Agree, End.Agree, L.finish]

/-- If Vellvm's run returns and every LLVM2Lean run of `m` ends in UB, E3 fails. -/
theorem not_E3_of_allUB {ι : PtrMap} {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {v} (hs : startL m file = some (f, pure [])) (hV : ObsV (runV p) (.fin {} (.ret v)))
    (hL : ∀ o, ∃ l w s, runL m f (pure []) o = .ret l (.error (.ub w), s)) :
    ¬ E3 ι p m file := by
  rintro ⟨f', args, hs', oV, hV', o, hA⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs').symm
  rw [ObsV.unique hV' hV] at hA
  obtain ⟨l, w, s, hr⟩ := hL o
  rw [hr] at hA
  exact not_agree_ret_ub hA

theorem start_d41 : startL prog "D-0041.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := prog.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **E3 fails on D-0041.ll, at every oracle**: Vellvm returns `i32 0`, and every LLVM2Lean run
is UB (`D0041AllOracle.D0041_llvm2lean_all`). -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι d41P prog "D-0041.ll" :=
  not_E3_of_allUB start_d41 obs_d41 fun o => by
    obtain ⟨l, w, s, h⟩ := D0041AllOracle.D0041_llvm2lean_all o
    exact ⟨l, w, s, (Equiv.Whole.Glue.runL_nil _ _ _).trans h⟩

theorem start_d41b : startL progB "D-0041-b.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := progB.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **E3 fails on D-0041-b.ll, at every oracle**: Vellvm returns `i32 7`, and every LLVM2Lean run
is UB (`D0041AllOracle.D0041_llvm2lean_b_all`). -/
theorem not_E3_b (ι : PtrMap) : ¬ E3 ι d41bP progB "D-0041-b.ll" :=
  not_E3_of_allUB start_d41b obs_d41b fun o => by
    obtain ⟨l, w, s, h⟩ := D0041AllOracle.D0041_llvm2lean_b_all o
    exact ⟨l, w, s, (Equiv.Whole.Glue.runL_nil _ _ _).trans h⟩

/-! ### The control (rule 6): `call_ctl.ll` calls `@f` and does not access its address -/

open Equiv.Whole.PrefixLockLkPostRet (callCtlP callCtlM)

theorem ctl_run0 : Equiv.Differences.D0045.quietRet (Exec.run {} callCtlM (Exec.callSetup callCtlM 1 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem start_ctl : startL callCtlM "call_ctl.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := callCtlM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6**: on the control, E3 holds (both `i32 0` at `Orc.zero`), so `not_E3` turns on the
access through `@f` and not on the shape of the statement. -/
theorem E3_ctl (ι : PtrMap) : E3 ι callCtlP callCtlM "call_ctl.ll" := by
  refine ⟨1, pure [], start_ctl, _, obs_ctl, Orc.zero, ?_⟩
  obtain ⟨s, hr⟩ := Equiv.Differences.D0045.quietRet_some ctl_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} callCtlM 1 [] Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 0)⟩
end L

end Equiv.Differences.D0041E3
