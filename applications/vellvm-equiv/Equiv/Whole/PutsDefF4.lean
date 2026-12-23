import Equiv.Whole.VStep4Examples

/-!
# Rule 6 for `NoLibHead` on a module-defined `@puts`

`GlueF4.libIO? q i` is relative to the module: a call of `@puts`/`@putchar` is a library head only
when `q` declares that name, as Vellvm's `library_functions` binds a library function only for a
declared name (`Libraries.lean:152`). This file is the **instance side** of that guard.

The program is `data/runhyp/puts_defined.ll` (`pdP`): it
defines `define i32 @puts(i32 %x) { ret i32 %x }`, declares nothing, and `@main` calls
`@puts(i32 1)`. Both semantics run the body and return `1`: Vellvm in Lean
`Program terminated with: i32 1`, `llvm2lean-run` `verdict ret, value 1`; LLVM2Lean's front end accepts
the definition because `i32(i32)` is not the library prototype, `checkLibcDefinitions`).

From main's real entry (`interpreter_main_entry_F4_pre`, as in `VStep4CallExamples.reach4_cs`), the
head `%r = call i32 @puts(i32 1)` takes the real `VStep.call` into the defined `@puts`. Its head is
not a `libIO?` head (`pd_not_io`: no declaration), so `NoLibHead` holds and the step is a `VStep4`
through `.inl`; both the call head and `@puts`'s entry are `Reach4 pdP` positions (`reach4_pd`).
Under the name-only `libIO?` this head was excluded and `Reach4 pdP` stopped at main's
entry. The mutation side is unchanged: `PutsF4Global.vstep4_puts_lib` (a *declared* `@puts` head
steps only by `LibCallStep`). Standard axioms only.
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

namespace Equiv.Whole.PutsDefF4

open Equiv.Whole.RunHypF3Reach
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead libIntr? libIO? LibCallStep)

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def pdP : Equiv.Fragment.Prog := vellvm_ast% "data/runhyp/puts_defined.ll.v.ast"
def pdV : VProg := vellvm_prog% "data/runhyp/puts_defined.ll.v.ast"

theorem lower_pd : lower pdP = pdV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs pdP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs pdP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs pdP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, pdP, pdV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def putsDf : definition dtyp (cfg dtyp) := pdV.m_definitions[0]!
def mainDf : definition dtyp (cfg dtyp) := pdV.m_definitions[1]!
def putsB0 : block dtyp := (blks (df_instrs putsDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
theorem pddefs : pdV.m_definitions = [putsDf, mainDf] := by unfold putsDf mainDf pdV; rfl

theorem pdfacts : RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    RM.find (init (df_instrs putsDf)) (ocfg_map (blks (df_instrs putsDf))) = some putsB0 ∧
    (df_args mainDf).length = 2 ∧ dc_name (df_prototype putsDf) = Name (string% "puts") ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧ ∃ md,
    blk_code mainB0 = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "puts"))))
      [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])] [] []), md)] :=
  ⟨rfl, rfl, rfl, rfl, by rw [Equiv.Sim.VMainF1.main_str]; rfl, _, rfl⟩

/-- `@main`'s head `call i32 @puts(i32 1)` calls a function named `puts`, but `pdP` declares no
`@puts`, so it is not a `libIO?` head. -/
theorem pd_not_io (md : List (metadata dtyp)) :
    libIO? (lower pdP) ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "puts"))))
      [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])] [] []), md) = false :=
  GlueF4.libIO?_nil (by rw [lower_pd]; rfl) _

/-- **The real call into a module-defined `@puts` is a `VStep4` step**:
at main's head `call i32 @puts(i32 1)` on `puts_defined.ll`, the real `VStep.call` into the
definition `@puts` satisfies `NoLibHead`, so it is a `VStep4` step through `.inl`, and both the call
head and `@puts`'s entry (one caller on the stack) are `Reach4` positions. -/
theorem reach4_pd : ∃ F x0 y md, x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global (Name (string% "puts"))))
      [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])] [] []), md)] ∧
    VStep (lower pdP) F x0 y ∧ NoLibHead (lower pdP) x0 ∧ VStep4 (lower pdP) F x0 y ∧
    Reach4 pdP F x0 ∧ Reach4 pdP F y ∧ y.callers.length = 1 := by
  have hrv : runV pdP = interpreter [string.ofString "todo"] (link_all [pdP] []) :=
    congrArg (fun a => interpreter [a] (link_all [pdP] [])) (by decide +kernel)
  obtain ⟨hfindM, hfindS, hlen, hnS, hnM, md, hcode⟩ := pdfacts
  have hnd : ((pdV.m_declarations ++ pdV.m_definitions.map df_prototype).map dc_name ++
      pdV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [pdP] []) pdV mainDf lower_pd
      (by decide +kernel) hnd
      (by rw [pddefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [pddefs]; simp) hnM
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 pdV s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨fvS, hfvS, hlkS⟩ := hds putsDf (by rw [pddefs]; simp)
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args mainDf) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry pdV F fv (mainArgs pa) s0 ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨mainDf, mainB0, bs, [], allocaSt σp, allocaSt σp, va, by rw [pddefs]; simp, hnM, hfv, hfindM,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "puts") = none := by decide +kernel
  have hfv' : Maps.lookup (Name (string% "puts")) (globals s) = some fvS := by
    rw [← hnS]; exact hfvS
  obtain ⟨dvs, hdvs⟩ : ∃ dvs, ([((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])] :
      List ((dtyp × exp dtyp) × List param_attr)).mapM
      (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some dvs := ⟨_, rfl⟩
  have st1 := VStep.call (q := pdV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
    _ _ _ _ _ putsDf putsB0 (by show mainB0.blk_code = _; rw [hcode]) rfl
    (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) (string% "puts") _ [] md
      (some va) hint rfl rfl k s dvs fvS hdvs hfv') hlkS (by rw [pddefs]; simp) hfvS hfindS
  have hn0 : NoLibHead pdV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : mainB0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1
    exact ⟨by with_unfolding_all rfl, lower_pd ▸ pd_not_io md⟩
  have hR0 : Reach4 pdP F ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_pd ▸ hx0, .refl _, lower_pd ▸ .inr ⟨hpin4, hV⟩,
      Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_pd ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩
  have st4 : VStep4 pdV F _ _ := ⟨.inl ⟨st1, hn0⟩, rfl⟩
  have hc : (⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ : VPos).top.code = mainB0.blk_code := rfl
  rw [hcode] at hc
  rw [lower_pd]
  refine ⟨F, _, _, md, hc, st1, hn0, st4, hR0, ?_, rfl⟩
  exact ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_pd ▸ hx0,
    lower_pd ▸ .step st4 (.refl _), lower_pd ▸ .inr ⟨hpin4, hV⟩,
    Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_pd ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩

end Equiv.Whole.PutsDefF4
