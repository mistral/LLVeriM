import Equiv.Ops.MemIntrStep
import Equiv.Ops.HeapNotDeadF4Examples
import Equiv.Corr.Literal
import Equiv.Corr.Sound
import Equiv.Corr.FragmentF4
import Equiv.FragmentXMono
import Equiv.Whole.ExamplesRunF1

/-!
# The memset pairs

The two pinned memset pairs (`data/p3d-programs/F4/memset.ll`, i32 7, and `memset_poison.ll`,
i32 9) are in F4 and F4fr, pass `scalarParamsD` and are related by `CorrP`, all by
`decide +kernel`. The mutation `mut/memset_volatile.ll` (isvolatile = `true`) is outside F4 and
F4fr: `libArgsOk` wants the literal `false`, so the call-site lemmas of `MemIntrStep` never meet
a volatile memset.

The op-level instance follows `memset.ll`'s `main` on LLVM2Lean's memory: `alloca [4 x i8]`, then
`Mem.memset` (what `memsetExec_run` reduces the call to) of 7, resp. poison, over the 4 bytes;
the byte at offset 2 reads back 7 (resp. poison), and the memory keeps `HeapNotDead` and
`CopyStack` (`heapNotDead?_sound`/`copyStack?_sound`, by `decide +kernel`). The mutation: a 5-byte
memset of the 4-byte block is UB, the alternative the call-site lemmas exclude through `AccessOk`.
-/

namespace Equiv.Ops.MemIntrStepExamples
open Equiv Equiv.Corr Equiv.Whole
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! `typ_to_dtyp` on the types of the two programs (as in `ExamplesRunF2`/`ExamplesRunCommon`). -/
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Array (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option linter.unusedSimpArgs false

def memsetP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/memset.ll.v.ast"
def memsetM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/memset.ll"

theorem inF4_memset : Equiv.Fragment.InF4 memsetP := by decide +kernel
theorem inF4fr_memset : Equiv.Fragment.InF4fr memsetP := by decide +kernel
theorem scalarParams_memset : Equiv.Corr.scalarParamsD memsetP = true := by decide +kernel
def memsetV : VProg := vellvm_prog% "data/p3d-programs/F4/memset.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_memset : lower memsetP = memsetV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs memsetP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs memsetP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs memsetP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, memsetP, memsetV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_memset : CorrP memsetP memsetM :=
  ⟨lower_memset ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def memsetPoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/memset_poison.ll.v.ast"
def memsetPoisonM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/memset_poison.ll"

theorem inF4_memsetPoison : Equiv.Fragment.InF4 memsetPoisonP := by decide +kernel
theorem inF4fr_memsetPoison : Equiv.Fragment.InF4fr memsetPoisonP := by decide +kernel
theorem scalarParams_memsetPoison : Equiv.Corr.scalarParamsD memsetPoisonP = true := by decide +kernel
def memsetPoisonV : VProg := vellvm_prog% "data/p3d-programs/F4/memset_poison.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_memsetPoison : lower memsetPoisonP = memsetPoisonV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs memsetPoisonP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs memsetPoisonP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs memsetPoisonP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, memsetPoisonP, memsetPoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_memsetPoison : CorrP memsetPoisonP memsetPoisonM :=
  ⟨lower_memsetPoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-- Mutation: `memset.ll` with `isvolatile = true`. -/
def memsetVolatileP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/p3d-programs/F4/mut/memset_volatile.ll.v.ast"

theorem not_inF4_memsetVolatile : ¬ Equiv.Fragment.InF4 memsetVolatileP := by decide +kernel
theorem not_inF4fr_memsetVolatile : ¬ Equiv.Fragment.InF4fr memsetVolatileP := by decide +kernel

/-! ## Op-level instance on LLVM2Lean's memory -/

section Mem
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Ops Equiv.Ops.HeapNotDeadF4Examples

/-- `alloca [4 x i8]` in a fresh frame, then `memset(p, v, len)`. -/
def mset (len : Nat) (v : PVal 8) : Except Outcome (Ptr × Mem) := do
  let (p, m) ← (Mem.empty.pushFrame).alloca 4 1 false 4096
  let m ← m.memset (.val p) v len
  return (p, m)

/-- The byte at offset `k` of the block, after `r`. -/
def loadAt (r : Except Outcome (Ptr × Mem)) (k : Nat) : Option (PVal 8) :=
  match r.bind fun (p, m) => m.load (.int 8) (.val { p with off := p.off + BitVec.ofNat 64 k }) 1 with
  | .ok (.int 8 v) => some v
  | _ => none

theorem mset_load : loadAt (mset 4 (.val 7)) 2 = some (.val 7) := by decide +kernel
theorem mset_poison_load : loadAt (mset 4 .poison) 0 = some .poison := by decide +kernel

theorem mset_inv : HeapNotDead (memOf (mset 4 (.val 7))) ∧ CopyStack (memOf (mset 4 (.val 7))) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩
theorem mset_poison_inv :
    HeapNotDead (memOf (mset 4 .poison)) ∧ CopyStack (memOf (mset 4 .poison)) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-- Mutation: a memset one byte past the block's end is UB. -/
theorem mset_oob_ub : (match mset 5 (.val 7) with | .error (.ub _) => true | _ => false) = true := by
  decide +kernel

end Mem

end Equiv.Ops.MemIntrStepExamples
