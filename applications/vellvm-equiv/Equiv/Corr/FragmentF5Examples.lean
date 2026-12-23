import Equiv.Corr.FragmentF5
import Equiv.Whole.ExamplesRunF5F6
import Equiv.Corr.Literal
import Equiv.Corr.ScalarParamsF5Examples

/-!
# `InF5D`, `InF5L`, `scalarParamsD5`: instances and mutations

**Instances.** The nine F5 corpus pairs of `Equiv.Whole.ExamplesRunF5F6` (`data/p3d-programs/F5`):
each lowered program is in `InF5D` and each module in `InF5L`, decided by the kernel, and
`inF5L_of_corrP` applies to each with all its premises discharged (`inF5_*`, `corrP_*` from
`ExamplesRunF5F6`, `scalarParamsD5` by the kernel). Together they exercise every new arm:
`fadd`/`fsub`/`fmul`/`fdiv` (`fadd_double`), `fneg` (`fneg`), `fcmp` (`fcmp_float`, `qnan_uno`),
a φ-node of `double` (`fcmp_branch`), `fpext`/`fptrunc` (`fpext_fptrunc`), `fptosi`/`fptoui`/
`sitofp`/`uitofp` (`itofp`), the scalar `bitcast`s (`bitcast_float`), a `0x` literal (`qnan_uno`).
None of them is in F4 on either side (`not_inF4D_*`, `not_inF4L_*`): the instances are F5's own.

**Mutations.**
* `mut/fadd_fp80.ll` (`x86_fp80` arithmetic): not in `InF5D`. LLVM2Lean's parser rejects it, so
  its `InF5L` twin is `fadd half` (`halfM`): not in `InF5L`.
* `mut/store_ptr.ll` (a `ptr` stored to memory, F6): not in `InF5D`, not in `InF5L`.
* One-token changes of `fadd_double.ll` on LLVM2Lean's side (`frem`, an `nnan` flag, `contract`),
  of `itofp.ll` (`uitofp i64 … to float`, D-0033) and of `fpext_fptrunc.ll` (`fpext` to
  `fp128`): not in `InF5L`. The same changes on Vellvm's side (`mapOpD`): not in `InF5D`.
* `scalarParamsD5`: instance `fpParamP` and mutation `aggParamP` are reused from
  `Corr.ScalarParamsF5Examples`. On LLVM2Lean's side, a module with
  `define double @f(double %x)` called from `@main` is in `InF5L`, and its `<2 x float>` twin is
  not.

**Instances and mutations of `data/f5-corr/`**:
* `freeze_double.ll` (`freeze double`): in `InF5fr`, not in `InF5`; `inF5frL_of_corrP` applies
  with every premise discharged. Mutation `freeze_ptr.ll`: not in `InF5fr`, `InF5frD`.
* `double_mem_call.ll` (`double` `alloca`/`store`/`load`, `define double @f(double %x)` called
  from `@main`): in `InF5`, `InF5D`, `InF5L`, `scalarParamsD5`; `inF5L_of_corrP` and
  `sigF5L_of_protoRel` apply. Mutation `vec_mem_call.ll` (`<2 x float>`): in none of them.
-/

namespace Equiv.Corr.FragmentF5Examples

open Equiv.Corr Equiv.Whole.ExamplesRunF5F6
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG
open Vellvm.Syntax.DynamicTypes (dtyp)

/-! ## Instances: the nine F5 corpus pairs -/

theorem inF5D_bitcast_float : InF5D F5_bitcast_floatV := by decide +kernel
theorem inF5D_fadd_double : InF5D F5_fadd_doubleV := by decide +kernel
theorem inF5D_fcmp_branch : InF5D F5_fcmp_branchV := by decide +kernel
theorem inF5D_fcmp_float : InF5D F5_fcmp_floatV := by decide +kernel
theorem inF5D_fneg : InF5D F5_fnegV := by decide +kernel
theorem inF5D_fpext_fptrunc : InF5D F5_fpext_fptruncV := by decide +kernel
theorem inF5D_fptosi_poison : InF5D F5_fptosi_poisonV := by decide +kernel
theorem inF5D_itofp : InF5D F5_itofpV := by decide +kernel
theorem inF5D_qnan_uno : InF5D F5_qnan_unoV := by decide +kernel

theorem inF5L_bitcast_float : InF5L F5_bitcast_floatM := by decide +kernel
theorem inF5L_fadd_double : InF5L F5_fadd_doubleM := by decide +kernel
theorem inF5L_fcmp_branch : InF5L F5_fcmp_branchM := by decide +kernel
theorem inF5L_fcmp_float : InF5L F5_fcmp_floatM := by decide +kernel
theorem inF5L_fneg : InF5L F5_fnegM := by decide +kernel
theorem inF5L_fpext_fptrunc : InF5L F5_fpext_fptruncM := by decide +kernel
theorem inF5L_fptosi_poison : InF5L F5_fptosi_poisonM := by decide +kernel
theorem inF5L_itofp : InF5L F5_itofpM := by decide +kernel
theorem inF5L_qnan_uno : InF5L F5_qnan_unoM := by decide +kernel

/-- The instances are F5's own: no pair is in F4 on either side. -/
theorem not_inF4D_fadd_double : ¬ InF4D F5_fadd_doubleV := by decide +kernel
theorem not_inF4L_fadd_double : ¬ InF4L F5_fadd_doubleM := by decide +kernel
theorem not_inF4D_bitcast_float : ¬ InF4D F5_bitcast_floatV := by decide +kernel
theorem not_inF4L_bitcast_float : ¬ InF4L F5_bitcast_floatM := by decide +kernel

/-! ### `inF5L_of_corrP` with every premise discharged

`hd` is `lower_F5`'s conclusion, here by the lowering equation and the kernel, so each instance
also checks the statement of `lower_F5` on the pair (`InF5 p → InF5D (lower p)`). -/

theorem inF5L_of_corrP_bitcast_float : InF5L F5_bitcast_floatM :=
  inF5L_of_corrP (lower_F5_bitcast_float ▸ inF5D_bitcast_float) inF5_F5_bitcast_float
    (by decide +kernel) corrP_F5_bitcast_float
theorem inF5L_of_corrP_fadd_double : InF5L F5_fadd_doubleM :=
  inF5L_of_corrP (lower_F5_fadd_double ▸ inF5D_fadd_double) inF5_F5_fadd_double
    (by decide +kernel) corrP_F5_fadd_double
theorem inF5L_of_corrP_fcmp_branch : InF5L F5_fcmp_branchM :=
  inF5L_of_corrP (lower_F5_fcmp_branch ▸ inF5D_fcmp_branch) inF5_F5_fcmp_branch
    (by decide +kernel) corrP_F5_fcmp_branch
theorem inF5L_of_corrP_fcmp_float : InF5L F5_fcmp_floatM :=
  inF5L_of_corrP (lower_F5_fcmp_float ▸ inF5D_fcmp_float) inF5_F5_fcmp_float
    (by decide +kernel) corrP_F5_fcmp_float
theorem inF5L_of_corrP_fneg : InF5L F5_fnegM :=
  inF5L_of_corrP (lower_F5_fneg ▸ inF5D_fneg) inF5_F5_fneg (by decide +kernel) corrP_F5_fneg
theorem inF5L_of_corrP_fpext_fptrunc : InF5L F5_fpext_fptruncM :=
  inF5L_of_corrP (lower_F5_fpext_fptrunc ▸ inF5D_fpext_fptrunc) inF5_F5_fpext_fptrunc
    (by decide +kernel) corrP_F5_fpext_fptrunc
theorem inF5L_of_corrP_fptosi_poison : InF5L F5_fptosi_poisonM :=
  inF5L_of_corrP (lower_F5_fptosi_poison ▸ inF5D_fptosi_poison) inF5_F5_fptosi_poison
    (by decide +kernel) corrP_F5_fptosi_poison
theorem inF5L_of_corrP_itofp : InF5L F5_itofpM :=
  inF5L_of_corrP (lower_F5_itofp ▸ inF5D_itofp) inF5_F5_itofp (by decide +kernel) corrP_F5_itofp
theorem inF5L_of_corrP_qnan_uno : InF5L F5_qnan_unoM :=
  inF5L_of_corrP (lower_F5_qnan_uno ▸ inF5D_qnan_uno) inF5_F5_qnan_uno
    (by decide +kernel) corrP_F5_qnan_uno

/-! ## Mutations: the F5 corpus mutants -/

def fp80V : VProg := vellvm_prog% "data/p3d-programs/F5/mut/fadd_fp80.ll.v.ast"
def storePtrV : VProg := vellvm_prog% "data/p3d-programs/F5/mut/store_ptr.ll.v.ast"
def storePtrM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/mut/store_ptr.ll"

theorem not_inF5D_fp80 : ¬ InF5D fp80V := by decide +kernel
/-- LLVM2Lean has no module for `fadd_fp80.ll`: its parser rejects `x86_fp80` arithmetic. The
`InF5L` twin of this mutant is `halfM`, `fadd half`, which LLVM2Lean parses. -/
def halfM : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fadd half 1.5, 2.25
  %r = fptosi half %a to i32
  ret i32 %r
}"
theorem not_inF5L_half : ¬ InF5L halfM := by decide +kernel
theorem not_inF5D_storePtr : ¬ InF5D storePtrV := by decide +kernel
theorem not_inF5L_storePtr : ¬ InF5L storePtrM := by decide +kernel

/-! ## Mutations: one token on LLVM2Lean's side -/

/-- `fadd_double.ll` with `frem` for `fdiv` (Vellvm: no claim on `frem`). -/
def fremM : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fadd double 1.5, 2.25
  %b = fmul double %a, 4.0
  %c = fsub double %b, 0.5
  %d = frem double %c, 2.0
  %r = fptosi double %d to i32
  ret i32 %r
}"

/-- `fadd_double.ll` with `nnan` on the `fadd` (D-0034). -/
def nnanM : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fadd nnan double 1.5, 2.25
  %b = fmul double %a, 4.0
  %c = fsub double %b, 0.5
  %d = fdiv double %c, 2.0
  %r = fptosi double %d to i32
  ret i32 %r
}"

/-- `fadd_double.ll` with `contract` on the `fadd` and the `fmul` (D-0040: a contraction). -/
def contractM : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fmul contract double 1.5, 2.25
  %b = fadd contract double %a, 4.0
  %c = fsub double %b, 0.5
  %d = fdiv double %c, 2.0
  %r = fptosi double %d to i32
  ret i32 %r
}"

/-- `itofp.ll` with `uitofp i64 … to float` for `sitofp i32 … to float` (D-0033: above 32
bits). -/
def wideItofpM : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = uitofp i64 7 to float
  %b = uitofp i64 40 to double
  %c = fpext float %a to double
  %d = fadd double %b, %c
  %r = fptoui double %d to i32
  ret i32 %r
}"

/-- `fpext_fptrunc.ll` with `fpext` to `fp128` (LLVM2Lean rejects `x86_fp80` here). -/
def fpextFp128M : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fpext float 2.5 to fp128
  %r = fptosi fp128 %a to i32
  ret i32 %r
}"

/-- The base text of the one-token mutants is in F5 (so each mutant fails by its token). -/
def faddText : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = fadd double 1.5, 2.25
  %b = fmul double %a, 4.0
  %c = fsub double %b, 0.5
  %d = fdiv double %c, 2.0
  %r = fptosi double %d to i32
  ret i32 %r
}"

theorem inF5L_faddText : InF5L faddText := by decide +kernel
theorem not_inF5L_frem : ¬ InF5L fremM := by decide +kernel
theorem not_inF5L_nnan : ¬ InF5L nnanM := by decide +kernel
theorem not_inF5L_contract : ¬ InF5L contractM := by decide +kernel
theorem not_inF5L_wideItofp : ¬ InF5L wideItofpM := by decide +kernel
theorem not_inF5L_fpextFp128 : ¬ InF5L fpextFp128M := by decide +kernel

/-! ## Mutations: the same tokens on Vellvm's side -/

/-- Rewrite every `INSTR_Op` of a lowered program by `f`. -/
def mapOpD (f : exp dtyp → exp dtyp) (q : VProg) : VProg :=
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun
              | ((id, INSTR_Op e), md) => ((id, INSTR_Op (f e)), md)
              | x => x } } } }

/-- `fdiv` → `frem`. -/
def toFrem : exp dtyp → exp dtyp
  | OP_FBinop FDiv fm t a b => OP_FBinop FRem fm t a b
  | e => e

/-- `nnan` on `fadd`. -/
def addNnan : exp dtyp → exp dtyp
  | OP_FBinop FAdd fm t a b => OP_FBinop FAdd (Nnan :: fm) t a b
  | e => e

/-- `sitofp i32` → `uitofp i64` (D-0033). -/
def wideItofp : exp dtyp → exp dtyp
  | OP_Conversion (CONV_Pure Sitofp) _ a t' =>
      OP_Conversion (CONV_Pure (Uitofp false)) (.DTYPE_Base (.DTYPE_I 64)) a t'
  | e => e

theorem not_inF5D_frem : ¬ InF5D (mapOpD toFrem F5_fadd_doubleV) := by decide +kernel
theorem not_inF5D_nnan : ¬ InF5D (mapOpD addNnan F5_fadd_doubleV) := by decide +kernel
theorem not_inF5D_wideItofp : ¬ InF5D (mapOpD wideItofp F5_itofpV) := by decide +kernel

/-! ## `scalarParamsD5` -/

/- `scalarParamsD5`'s instance (`fpParamP`, a `double` parameter: in F5, passes `scalarParamsD5`,
fails `scalarParamsD`) and mutation (F2's `aggParamP`, `{i32}`: fails `scalarParamsD5`) are
`Corr.ScalarParamsF5Examples`'s, reused here rather than restated. -/
example : scalarParamsD5 ScalarParamsF5Examples.fpParamP = true :=
  ScalarParamsF5Examples.scalarParams5_fpParam
example : scalarParamsD5 Equiv.Whole.F2Examples.aggParamP = false :=
  ScalarParamsF5Examples.not_scalarParams5_aggParam

/-- A `double` parameter and result on LLVM2Lean's side. -/
def dblSigM : LLVM2Lean.IR.Module := ll_text% "define double @f(double %x) {
entry:
  %y = fadd double %x, 1.0
  ret double %y
}

define i32 @main() {
entry:
  %a = call double @f(double 2.0)
  %r = fptosi double %a to i32
  ret i32 %r
}"

/-- Its `<2 x float>` twin: no floating-point vector in F5. -/
def vecSigM : LLVM2Lean.IR.Module := ll_text% "define <2 x float> @f(<2 x float> %x) {
entry:
  ret <2 x float> %x
}

define i32 @main() {
entry:
  %a = call <2 x float> @f(<2 x float> zeroinitializer)
  ret i32 0
}"

theorem inF5L_dblSig : InF5L dblSigM := by decide +kernel
theorem not_inF4L_dblSig : ¬ InF4L dblSigM := by decide +kernel
theorem not_inF5L_vecSig : ¬ InF5L vecSigM := by decide +kernel

section NewPairs
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel
  Vellvm.Syntax.ModuleRefs
attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void
  Equiv.Whole.ExamplesRunCommon.t2d_Array Equiv.Whole.ExamplesRunCommon.t2d_Struct
  Equiv.Whole.ExamplesRunCommon.t2d_Vector_I Equiv.Whole.ExamplesRunCommon.t2d_FP
set_option linter.unusedSimpArgs false

/-! ## The `_fr` statements: a `freeze double`

`data/f5-corr/freeze_double.ll` (`freeze double 2.5`) is in `InF5fr` and not in `InF5`; its
lowered program is in `InF5frD` and not in `InF5D` (`fr = false` rejects every `freeze`), its
module is in `InF5frL`, and `inF5frL_of_corrP` applies with every premise discharged.
`data/f5-corr/freeze_ptr.ll` (`freeze ptr`) is not in `InF5fr` nor `InF5frD` (`ptrFreeD`). On
LLVM2Lean's side `instL5`'s `freeze` arm takes `tyL5`, which has `ptr` (as `instL4`'s `tyL3`):
`InF5frL` is a superset there, and the mutation is Vellvm's side only. -/

def frzDblP : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/freeze_double.ll.v.ast"
def frzDblV : VProg := vellvm_prog% "data/f5-corr/freeze_double.ll.v.ast"
def frzDblM : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/freeze_double.ll"

set_option maxRecDepth 10000 in
theorem lower_frzDbl : lower frzDblP = frzDblV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [frzDblP, frzDblV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem inF5fr_frzDbl : Equiv.Fragment.InF5fr frzDblP := by decide +kernel
theorem not_inF5_frzDbl : ¬ Equiv.Fragment.InF5 frzDblP := by decide +kernel
theorem inF5frD_frzDbl : InF5frD frzDblV := by decide +kernel
theorem not_inF5D_frzDbl : ¬ InF5D frzDblV := by decide +kernel
theorem inF5frL_frzDbl : InF5frL frzDblM := by decide +kernel
theorem not_inF5L_frzDbl : ¬ InF5L frzDblM := by decide +kernel
theorem corrP_frzDbl : CorrP frzDblP frzDblM :=
  ⟨lower_frzDbl ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem inF5frL_of_corrP_frzDbl : InF5frL frzDblM :=
  inF5frL_of_corrP (lower_frzDbl ▸ inF5frD_frzDbl) inF5fr_frzDbl (by decide +kernel) corrP_frzDbl

def frzPtrP : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/freeze_ptr.ll.v.ast"
def frzPtrV : VProg := vellvm_prog% "data/f5-corr/freeze_ptr.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_frzPtr : lower frzPtrP = frzPtrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [frzPtrP, frzPtrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem not_inF5fr_frzPtr : ¬ Equiv.Fragment.InF5fr frzPtrP := by decide +kernel
theorem not_inF5frD_frzPtr : ¬ InF5frD frzPtrV := by decide +kernel

/-! ## `double` in memory and in a signature on a `CorrP` pair

`data/f5-corr/double_mem_call.ll`: `define double @f(double %x)` with `alloca double`,
`store double … align 8`, `load double … align 8`, called from `@main`. It is in `InF5`,
`InF5D`, `InF5L`, passes `scalarParamsD5`, and `inF5L_of_corrP` (so `sigF5L_of_protoRel`)
applies with every premise discharged. Its mutation `data/f5-corr/vec_mem_call.ll`, with
`<2 x float>` for `double`, is in none of `InF5`, `InF5D`, `InF5L`. -/

def dblMemP : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/double_mem_call.ll.v.ast"
def dblMemV : VProg := vellvm_prog% "data/f5-corr/double_mem_call.ll.v.ast"
def dblMemM : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/double_mem_call.ll"

set_option maxRecDepth 10000 in
theorem lower_dblMem : lower dblMemP = dblMemV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dblMemP) =
    some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs dblMemP) =
    some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dblMemP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, dblMemP, dblMemV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem inF5_dblMem : Equiv.Fragment.InF5 dblMemP := by decide +kernel
theorem inF5D_dblMem : InF5D dblMemV := by decide +kernel
theorem inF5L_dblMem : InF5L dblMemM := by decide +kernel
theorem not_inF4L_dblMem : ¬ InF4L dblMemM := by decide +kernel
theorem scalarParamsD5_dblMem : scalarParamsD5 dblMemP = true := by decide +kernel
theorem corrP_dblMem : CorrP dblMemP dblMemM :=
  ⟨lower_dblMem ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem sigF5L_of_protoRel_dblMem : sigF5L dblMemM :=
  sigF5L_of_protoRel inF5_dblMem scalarParamsD5_dblMem corrP_dblMem.2
theorem inF5L_of_corrP_dblMem : InF5L dblMemM :=
  inF5L_of_corrP (lower_dblMem ▸ inF5D_dblMem) inF5_dblMem scalarParamsD5_dblMem corrP_dblMem

def vecMemP : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/vec_mem_call.ll.v.ast"
def vecMemV : VProg := vellvm_prog% "data/f5-corr/vec_mem_call.ll.v.ast"
def vecMemM : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/vec_mem_call.ll"

theorem not_inF5_vecMem : ¬ Equiv.Fragment.InF5 vecMemP := by decide +kernel
/-- `vecMemV` is Vellvm's program of the dump (`vellvm_prog%`, i.e. `lower vecMemP` as run). -/
theorem not_inF5D_vecMem : ¬ InF5D vecMemV := by decide +kernel
theorem not_inF5L_vecMem : ¬ InF5L vecMemM := by decide +kernel

end NewPairs

end Equiv.Corr.FragmentF5Examples
