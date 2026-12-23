import Equiv.Whole.MemF6InitF6Ext6Argc
import Equiv.Whole.EntryF6Examples
import Equiv.Ops.MemInvInitF6LExamples

/-!
# Rule 6 for (C)'s final forms

`MemF6InitF6Ext6Argc.memF6InitMain0_of_F6'` / `memF6InitArgc_of_F6'` exist for pointer-initialised
modules, where `ModF4` fails and the `ModF4` routes (`memF6_init_main0` / `_argc`) do not apply.
The instances are on two such probes, conditional on the named premises `hB0`/`hBa`
(`MemInvInitF6Back`'s Stmts) and `hnull` (`NullEntry6Main0`/`Argc`).
`hp` and `hc` are discharged.

* **`i32 @main()`** (`memF6InitMain0_PB`): `entry_f4_ptrinit.ll` (`@g = global i32 7`,
  `@p = global ptr @g`): `InF6` (`inF6_PB`), `CorrP` (`corrP_PB`), `ModF4` fails (`not_modF4_PB`).
  The conclusion's `initModule` binder is inhabited at the zero oracle
  (`MemInvInitF6LExamples.initModule_PB_o0`).
* **`i32 @main(i32, ptr)`** (`memF6InitArgc_PC`): `argc_ptrinit.ll`
  (`argc_f4.ll` plus `@p = global ptr @g`; Vellvm's AST by
  `harness/vast.py`, whose dump of `argc_f4.ll` is byte-identical to the recorded one). `InF6`,
  `CorrP` (the checker, `corr?_sound'` at `lower_PC`), and `NoPtrGlob6` fails
  (`not_noPtrGlob6_PC`: a pointer
  global). Every binder of `MemF6InitArgc` before its conclusion is inhabited at the zero oracle
  (`argcBinders_PC`): `mainIdx`, `@main`'s function and type, and `mainSetupL`'s actual run
  (kernel evaluation), which returns `argc = 1` and `argv`'s pointer.
* **Mutation** (`not_argcTy_PB`): `entry_f4_ptrinit.ll`'s `@main` is `i32 ()`, so the argc form's
  type binder fails there and `MemF6InitArgc PB mB` would hold vacuously; the argc form needs the
  argc probe.
-/

namespace Equiv.Whole.MemF6InitF6Ext6ArgcExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.MemF6InitF6Ext6Argc
open Equiv.Whole.MemF6InitF6Ext6 (NullEntry6Main0 NullEntry6Argc)
open Equiv.Ops.MemInvInitF4ModExamples (PB mB corrP_PB not_modF4_PB)
open Equiv.Ops.MemInvInitF6LExamples (o0)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## `i32 @main()`: `entry_f4_ptrinit.ll` -/

/-- **Instance (main0)**: `memF6InitMain0_of_F6'` at the pointer-global probe, where `ModF4` fails. -/
theorem memF6InitMain0_PB (hB0 : MemInvInitF6Back.MemInvInitBack6Main0Stmt)
    (hnull : NullEntry6Main0 PB mB) :
    EntryF6.MemF6InitMain0 PB mB ∧ ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨memF6InitMain0_of_F6' PB mB Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB hB0 hnull,
    not_modF4_PB⟩

/-- The conclusion's `initModule` binder is inhabited: the zero-oracle run returns. -/
theorem initModule_PB_ret : ∃ l sL,
    (letI : Who := Who.main; (IR.initModule mB : M Unit)).run o0 St.init = .ret l (.ok (), sL) :=
  Equiv.Ops.MemInvInitF6LExamples.initModule_PB_o0

/-- `entry_f4_ptrinit.ll`'s `@main` is function `0`. -/
theorem mainIdx_mB : Equiv.Whole.mainIdx mB = some 0 := by decide +kernel

/-- **Mutation**: `entry_f4_ptrinit.ll`'s `@main` is `i32 ()`, not `i32 (i32, ptr)`, so the argc
form's type binder fails there. -/
theorem not_argcTy_PB : ∀ fn, mB.funcs[0]? = some fn →
    fn.ty ≠ ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (match mB.funcs[0]? with
      | some fn => decide (fn.ty ≠ ⟨[.int 32, .ptr], .int 32, false⟩)
      | none => false) = true := by decide +kernel
  intro fn hfn
  rw [hfn] at h
  simpa using h

/-! ## `i32 @main(i32, ptr)`: `argc_ptrinit.ll` -/

/-- `argc_ptrinit.ll`: `@g = global i32 7`, `@p = global ptr @g`, `@main(i32 %argc, ptr %argv)`
returns `@g + argc`. -/
def PC : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/argc_ptrinit.ll.v.ast"
def mC : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/argc_ptrinit.ll"

theorem inF6_PC : Equiv.Fragment.InF6 PC := by decide +kernel

@[local simp] private theorem typ_to_dtyp_I' (env) (sz) :
    typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Pointer' (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Function' (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option linter.unusedSimpArgs false

def VC : Equiv.Corr.VProg := vellvm_prog% "fixtures/vtests/argc_ptrinit.ll.v.ast"

set_option maxRecDepth 10000 in
/-- `lower PC` is the Vellvm program `VC` (as `MemInvInitF4ModExamples.lower_PB`). -/
theorem lower_PC : Equiv.Corr.lower PC = VC := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PC) =
      some ([], [[], []]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PC = C at h0
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, PC, VC, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PC : Equiv.Corr.CorrP PC mC :=
  ⟨lower_PC ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- The probe has a pointer-typed global, so it is outside `NoPtrGlob6` (the `ModF4` route's
scope). -/
theorem not_noPtrGlob6_PC : Equiv.Whole.EntryF6.NoPtrGlob6 PC = false := by decide +kernel

/-- **Instance (argc)**: `memF6InitArgc_of_F6'` at the argc pointer-global probe. -/
theorem memF6InitArgc_PC (hBa : MemInvInitF6Back.MemInvInitBack6ArgcStmt)
    (hnull : NullEntry6Argc PC mC) : EntryF6.MemF6InitArgc PC mC :=
  memF6InitArgc_of_F6' PC mC inF6_PC corrP_PC hBa hnull

/-- The zero-oracle `mainSetupL` run of `argc_ptrinit.ll`. -/
def runPC :=
  (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init

/-- **`MemF6InitArgc`'s binders are inhabited** on the probe: `@main` is function `0` of type
`i32 (i32, ptr)`, and `mainSetupL`'s actual run at the zero oracle returns `argc = 1` and `argv`'s
pointer (kernel evaluation). -/
theorem argcBinders_PC : Equiv.Whole.mainIdx mC = some 0 ∧
    (∃ fn, mC.funcs[0]? = some fn ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) ∧
    ∃ pl sL, runPC = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have h : (match mC.funcs[0]? with
        | some fn => decide (fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
        | none => false) = true := by decide +kernel
    split at h
    · rename_i fn hfn
      exact ⟨fn, hfn, by simpa using h⟩
    · cases h
  · have h : (match runPC with
        | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, _) =>
            decide (v = 1) && decide (fa = {})
        | _ => false) = true := by decide +kernel
    split at h
    · rename_i v pl fa sL heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨pl, sL, heq⟩
    · cases h

end Equiv.Whole.MemF6InitF6Ext6ArgcExamples
