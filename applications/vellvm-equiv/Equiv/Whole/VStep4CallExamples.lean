import Equiv.Whole.VStep4Examples

/-!
# Rule-6 instance of `VStep4`'s environment conjunct on a call

`GlueF4.VStep4` requires `y.st.2.2 = x.st.2.2`. `VStep4Examples.reach4_d9` shows it on an `alloca` and
a `store`, which keep the global environment by `rfl`. The case of interest is a
`VStep.call`, whose target's environment comes from the call-time state `s1` (`callSt s1`). This
file shows that the **real** call step is kept.

The program is `data/runhyp/call_spin.ll`: `@main` calls `@spin`, which diverges silently
(`entry: br label %loop; loop: br label %loop`). From main's real entry (`interpreter_main_entry_F4_pre`,
as in `reach4_d9`), the call head `call void @spin()` takes `VStep.call` with `s1` the actual
call-time state `s`. Its `TauTo` premise is `Call.VRun_call_to_event`, the callee's address is
`spin`'s binding in `s.2.2`, and the target is `spin`'s entry block at `callSt s spinDf []`, whose
environment is `s.2.2`. So the step is a `VStep4` step (`.inl` with `NoLibHead`, and the
conjunct by `rfl`), and the callee's entry is in `Reach4 csP` (`reach4_cs`): the real position
after a call into a silently diverging callee is still reachable in F4's machine.

The ghost `VStep.call` at that same head (the same premises with `s1.2.2` rebound) is the
mutation. It is not built here: its `TauTo` premise holds at an arbitrary `s1` only because both
sides spin once the callee runs, which needs a divergence proof of `@spin` through every `Runner`
with `mcfg_ctx F`.
`VStep4.not_genv_change` and `VStep4Examples.ghost_genv_d9` exclude its target. Standard axioms
only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Equiv.Whole.VStep4CallExamples

open Equiv.Whole.RunHypF3Reach
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead libIntr? libIO?)

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def csP : Equiv.Fragment.Prog := vellvm_ast% "data/runhyp/call_spin.ll.v.ast"
def csV : VProg := vellvm_prog% "data/runhyp/call_spin.ll.v.ast"

theorem lower_cs : lower csP = csV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "spin")) (callee_attrs csP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs csP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs csP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, csP, csV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def spinDf : definition dtyp (cfg dtyp) := csV.m_definitions[0]!
def mainDf : definition dtyp (cfg dtyp) := csV.m_definitions[1]!
def spinB0 : block dtyp := (blks (df_instrs spinDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
theorem csdefs : csV.m_definitions = [spinDf, mainDf] := by unfold spinDf mainDf csV; rfl

theorem csfacts : RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    RM.find (init (df_instrs spinDf)) (ocfg_map (blks (df_instrs spinDf))) = some spinB0 ∧
    (df_args mainDf).length = 2 ∧ dc_name (df_prototype spinDf) = Name (string% "spin") ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧ ∃ md,
    blk_code mainB0 = [((IVoid 0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "spin")))) [] [] []), md)] :=
  ⟨rfl, rfl, rfl, rfl, by rw [Equiv.Sim.VMainF1.main_str]; rfl, _, rfl⟩

/-- **The real call into a silently diverging callee is a `VStep4` step**: at main's call head on
`call_spin.ll`, the `VStep.call` with the actual call-time state keeps the global environment, and
both the call head and the callee's entry (one caller on the stack) are `Reach4` positions. -/
theorem reach4_cs : ∃ F x0 y, VStep (lower csP) F x0 y ∧ NoLibHead (lower csP) x0 ∧ VStep4 (lower csP) F x0 y ∧
    Reach4 csP F x0 ∧ Reach4 csP F y ∧ y.callers.length = 1 ∧ y.st.2.2 = x0.st.2.2 := by
  have hrv : runV csP = interpreter [string.ofString "todo"] (link_all [csP] []) :=
    congrArg (fun a => interpreter [a] (link_all [csP] [])) (by decide +kernel)
  obtain ⟨hfindM, hfindS, hlen, hnS, hnM, md, hcode⟩ := csfacts
  have hnd : ((csV.m_declarations ++ csV.m_definitions.map df_prototype).map dc_name ++
      csV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [csP] []) csV mainDf lower_cs
      (by decide +kernel) hnd
      (by rw [csdefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [csdefs]; simp) hnM
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 csV s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨fvS, hfvS, hlkS⟩ := hds spinDf (by rw [csdefs]; simp)
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args mainDf) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry csV F fv (mainArgs pa) s0 ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨mainDf, mainB0, bs, [], allocaSt σp, allocaSt σp, va, by rw [csdefs]; simp, hnM, hfv, hfindM,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "spin") = none := by decide +kernel
  have hfv' : Maps.lookup (Name (string% "spin")) (globals s) = some fvS := by
    rw [← hnS]; exact hfvS
  have st1 := VStep.call (q := csV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
    _ _ _ _ _ spinDf spinB0 (by show mainB0.blk_code = _; rw [hcode]) rfl
    (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IVoid 0) (DTYPE_Base DTYPE_Void) (string% "spin") [] [] md
      (some va) hint rfl rfl k s [] fvS rfl hfv') hlkS (by rw [csdefs]; simp) hfvS hfindS
  have hn0 : NoLibHead csV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : mainB0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by with_unfolding_all rfl⟩
  have hR0 : Reach4 csP F ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_cs ▸ hx0, .refl _, lower_cs ▸ .inr ⟨hpin4, hV⟩,
      Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_cs ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩
  have st4 : VStep4 csV F _ _ := ⟨.inl ⟨st1, hn0⟩, rfl⟩
  rw [lower_cs]
  refine ⟨F, _, _, st1, hn0, st4, hR0, ?_, rfl, rfl⟩
  exact ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_cs ▸ hx0,
    lower_cs ▸ .step st4 (.refl _), lower_cs ▸ .inr ⟨hpin4, hV⟩,
    Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_cs ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩

end Equiv.Whole.VStep4CallExamples
