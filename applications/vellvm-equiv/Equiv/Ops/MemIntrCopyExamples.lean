import Equiv.Ops.MemIntrCopy
import Equiv.Ops.MemIntrStepExamples

/-!
# The memcpy and memmove pairs

The pinned pairs `data/p3d-programs/F4/memcpy.ll` (two stack arrays, i32 5) and `memmove.ll`
(overlapping ranges in one stack array, i32 3) are in F4 and F4fr, pass `scalarParamsD` and are
related by `CorrP`, all by `decide +kernel`. `mut/memcpy_overlap.ll` is `memmove.ll` with
`llvm.memcpy`: it is still in F4 (overlap is not syntactic), and the copy is UB on both sides
(Vellvm: "memcpy with overlapping or non-equal src and dst memory locations"; LLVM2Lean:
`Mem.memcpy`'s overlap check), the UB alternative of `memcpyExec_agree`. The Vellvm message is
the one Vellvm's interpreter prints on the corpus case `bench/cases/f2/ll/memcpy_overlap.O0.ll`
(`data/vellvm-ocaml/.../memcpy_overlap.O0.ll.vellvm-i.json`: exit 2, "memcpy with overlapping
or non-equal src and dst memory locations"); on this pair the UB is covered generically by
`memcpyExec_agree`'s UB alternative.

The op-level instance follows the programs on LLVM2Lean's memory: `alloca`, a byte store, then
`Mem.memcpy`/`Mem.memmove` (what `copyExec_run` reduces the call to). The copied byte reads back,
the overlapping `memmove` is defined and moves the byte, the overlapping `memcpy` is UB, and the
memories keep `HeapNotDead` and `CopyStack` (`heapNotDead?_sound`/`copyStack?_sound`).
-/

namespace Equiv.Ops.MemIntrCopyExamples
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

def memcpyP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/memcpy.ll.v.ast"
def memcpyM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/memcpy.ll"

theorem inF4_memcpy : Equiv.Fragment.InF4 memcpyP := by decide +kernel
theorem inF4fr_memcpy : Equiv.Fragment.InF4fr memcpyP := by decide +kernel
theorem scalarParams_memcpy : Equiv.Corr.scalarParamsD memcpyP = true := by decide +kernel
def memcpyV : VProg := vellvm_prog% "data/p3d-programs/F4/memcpy.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_memcpy : lower memcpyP = memcpyV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs memcpyP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs memcpyP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs memcpyP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, memcpyP, memcpyV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_memcpy : CorrP memcpyP memcpyM :=
  ⟨lower_memcpy ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def memmoveP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/memmove.ll.v.ast"
def memmoveM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/memmove.ll"

theorem inF4_memmove : Equiv.Fragment.InF4 memmoveP := by decide +kernel
theorem inF4fr_memmove : Equiv.Fragment.InF4fr memmoveP := by decide +kernel
theorem scalarParams_memmove : Equiv.Corr.scalarParamsD memmoveP = true := by decide +kernel
def memmoveV : VProg := vellvm_prog% "data/p3d-programs/F4/memmove.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_memmove : lower memmoveP = memmoveV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memmove.p0.p0.i64")) (callee_attrs memmoveP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs memmoveP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs memmoveP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, memmoveP, memmoveV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_memmove : CorrP memmoveP memmoveM :=
  ⟨lower_memmove ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-- Mutation: `memmove.ll` with `llvm.memcpy`. It is in F4 (the overlap is a run-time fact); the
op-level `copy_overlap_ub` below is its UB. -/
def memcpyOverlapP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/p3d-programs/F4/mut/memcpy_overlap.ll.v.ast"

theorem inF4_memcpyOverlap : Equiv.Fragment.InF4 memcpyOverlapP := by decide +kernel

/-! ## Op-level instance on LLVM2Lean's memory -/

section Mem
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Ops Equiv.Ops.HeapNotDeadF4Examples

def offs (p : Ptr) (k : Nat) : Ptr := { p with off := p.off + BitVec.ofNat 64 k }

/-- `memcpy.ll`: two `alloca [4 x i8]`, `store i8 5` at offset 2 of the source, then
`memcpy(d, s, 4)`. Returns the destination and the memory. -/
def mcpy : Except Outcome (Ptr × Mem) := do
  let (s, m) ← (Mem.empty.pushFrame).alloca 4 1 false 4096
  let (d, m) ← m.alloca 4 1 false 4096
  let m ← m.store (.int 8) (.val (offs s 2)) (.int 8 (.val 5)) 1
  let m ← m.memcpy (.val d) (.val s) 4
  return (d, m)

/-- `memmove.ll` (`move := true`) and its mutation (`move := false`): `alloca [4 x i8]`,
`store i8 3` at offset 0, then a 3-byte copy from offset 0 to offset 1. -/
def mov (move : Bool) : Except Outcome (Ptr × Mem) := do
  let (a, m) ← (Mem.empty.pushFrame).alloca 4 1 false 4096
  let m ← m.store (.int 8) (.val a) (.int 8 (.val 3)) 1
  let m ← (if move then m.memmove else m.memcpy) (.val (offs a 1)) (.val a) 3
  return (a, m)

def loadAt (r : Except Outcome (Ptr × Mem)) (k : Nat) : Option (PVal 8) :=
  match r.bind fun (p, m) => m.load (.int 8) (.val (offs p k)) 1 with
  | .ok (.int 8 v) => some v
  | _ => none

theorem mcpy_load : loadAt mcpy 2 = some (.val 5) := by decide +kernel
theorem mcpy_inv : HeapNotDead (memOf mcpy) ∧ CopyStack (memOf mcpy) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-- The overlapping `memmove` is defined: the byte at offset 0 moves to offset 1. -/
theorem mov_load : loadAt (mov true) 1 = some (.val 3) := by decide +kernel
/-- `memmove` reads the whole source before writing: byte 2 gets the old byte 1 (never stored),
not the 3 a forward byte-by-byte copy would have propagated there. -/
theorem mov_reads_first : loadAt (mov true) 2 ≠ some (.val 3) := by decide +kernel
theorem mov_inv : HeapNotDead (memOf (mov true)) ∧ CopyStack (memOf (mov true)) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-- Mutation: the same overlapping copy by `memcpy` is UB. -/
theorem copy_overlap_ub : (match mov false with | .error (.ub _) => true | _ => false) = true := by
  decide +kernel

end Mem

end Equiv.Ops.MemIntrCopyExamples
