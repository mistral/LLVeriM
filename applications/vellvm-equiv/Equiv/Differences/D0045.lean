import Equiv.Whole.E3Examples

/-! # D-0045: an access through a wrapped `getelementptr`, the ¬E1 witness (DIFFERENCES.md)

Program `differences/D-0045.ll`: `store i32 42` to `%x = alloca i32`, two
`getelementptr i8 … i64 -2^63` (no flags), whose sum moves the address by `-2^64`, then
`load i32` through the result and `ret` it.

- **Vellvm** (`obs_d45`): UB. Addresses are unbounded integers (`IPtrInfinite.from_Z` has no
  modulus), so the load reads at `&x - 2^64`, where no byte is allocated: "Reading from unallocated
  memory." Proved by `vstep` on Vellvm's own run (`runV`).
- **LLVM2Lean** (`runL_d45`): `ret 42` at `Orc.zero`, evaluated in the kernel (`decide +kernel`).
  The offset is a 64-bit bitvector, so it wraps back to `0` and the load reads `%x`.
- **In F3** (`inF3_d45`, `decide +kernel`): the fragment alone does not exclude it; the F3..F6
  theorems need the run hypothesis AccessInRange.
- **¬E1** (`not_E1`): at `Orc.zero` the ends are UB against `ret 42`, so E2 fails, and E1 with it.
  Only `Orc.zero` is proved for LLVM2Lean (the recorded runs give `ret 42` in det and seeds 1-8,
  internal_choices 0); E1's failure needs no more.
-/

namespace Equiv.Differences.D0045
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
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
/-- D-0045.ll, Vellvm's parse (the pinned `vellvm -i`, Vellvm `7f0610c`). -/
def d45P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0045.v.ast"
def d45V : VProg := vellvm_prog% "differences/D-0045.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d45 : lower d45P = d45V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d45P, d45V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side**: the load through the wrapped pointer is UB. -/
theorem obs_d45 : ObsV (runV d45P) (.fin {} .ub) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d45P] []))) = d45V from lower_d45, d45V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- **D-0045.ll is in F3**, by the kernel. -/
theorem inF3_d45 : Equiv.Fragment.InF3 d45P := by decide +kernel

section L
open LLVM2Lean FVM LLVM2Lean.IR
/-- D-0045.ll, LLVM2Lean's front end. -/
def d45M : LLVM2Lean.IR.Module := ll_file% "differences/D-0045.ll"
/-- The returned value of a finished run of the fuelled driver with no output, if any. -/
def quietRet : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done out (.ok (.ret v), _), _) => if out.isEmpty then some v else none
  | _ => none

theorem quietRet_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : quietRet r = some v) :
    ∃ s, r = (.done #[] (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w =>
        simp only [quietRet] at h
        split at h
        · rename_i he; simp only [Option.some.injEq] at h; subst h
          simp only [Array.isEmpty_iff] at he; subst he; exact ⟨s, rfl⟩
        · cases h
      | _ => simp [quietRet] at h
    | error _ => simp [quietRet] at h
  | _ => simp [quietRet] at h

/-- LLVM2Lean's run of D-0045.ll at `Orc.zero`, evaluated in the kernel: `ret 42`. -/
theorem d45_run0 : quietRet (Exec.run {} d45M (Exec.callSetup d45M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

/-- **LLVM2Lean's side**: the run of `@main` at `Orc.zero` returns `i32 42`, with no output. -/
theorem runL_d45 : ObsL (runL d45M 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 42))) := by
  obtain ⟨s, hr⟩ := quietRet_some d45_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d45M 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d45 : startL d45M "D-0045.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d45M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end L

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0045.ll**: at `Orc.zero` Vellvm is UB and LLVM2Lean returns `i32 42`. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d45P d45M "D-0045.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d45] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_d45, runL_d45] at hA
  exact hA.2

/-- **E1 fails on D-0045.ll** (V-deviation), a program in F3 (`inF3_d45`): the D-0045 entry's
witness. Inside F3..F6 the theorems will exclude it by the run hypothesis AccessInRange
(RunHypF3; `RunHypF3Reach.not_accessInRange_d45`). -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d45P d45M "D-0045.ll" :=
  fun h => not_E2 ι h.E2
/-! ## D-0045-b: the wrapped pointer mixed by `llvm.memcpy` with its object's -/


@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
/-- D-0045-b.ll, Vellvm's parse. -/
def d45bP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0045-b.v.ast"
def d45bV : VProg := vellvm_prog% "differences/D-0045-b.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d45b : lower d45bP = d45bV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs d45bP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d45bP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d45bP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d45bP, d45bV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

/-- Vellvm's intrinsic table finds `memcpy` for the program's overloaded name. -/
theorem memcpy_find :
    Rocqlib.option_map Prod.snd (List.find? (fun (x : (_ × Bool) ×
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family) =>
      Vellvm.Semantics.IntrinsicsDefinitions.names_intrinsic x.1.snd x.1.fst
        (string% "memcpy.p0.p0.i64")) Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_table) =
      some .Intr_memcpy := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side** of D-0045-b: the load through the mixed pointer is UB (invalid provenance). -/
theorem obs_d45b : ObsV (runV d45bP) (.fin {} .ub) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d45bP] []))) = d45bV from lower_d45b, d45bV, memcpy_find,
    Vellvm.Semantics.Implementations.Memory.handle_memcpy, Vellvm.Semantics.Implementations.Memory.handle_memtransfer,
    Vellvm.Semantics.Implementations.Memory.memcpy, Vellvm.Semantics.Interfaces.Pointer.no_overlap]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

section Lb
open LLVM2Lean FVM LLVM2Lean.IR
/-- D-0045-b.ll, LLVM2Lean's front end. -/
def d45bM : LLVM2Lean.IR.Module := ll_file% "differences/D-0045-b.ll"

/-- LLVM2Lean's run of D-0045-b.ll at `Orc.zero`, evaluated in the kernel: `ret 42`. -/
theorem d45b_run0 : quietRet (Exec.run {} d45bM (Exec.callSetup d45bM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

/-- **LLVM2Lean's side** of D-0045-b: the run of `@main` at `Orc.zero` returns `i32 42`, with no
output. The offset wraps back to `0`, so the 4 copied bytes are `%x`'s own pointer's. -/
theorem runL_d45b : ObsL (runL d45bM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 42))) := by
  obtain ⟨s, hr⟩ := quietRet_some d45b_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d45bM 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

/-- Value mutation: the run does not return any other `i32`. -/
theorem d45b_run0_ne : quietRet (Exec.run {} d45bM (Exec.callSetup d45bM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) ≠ some (.int 32 (.val 0)) := by rw [d45b_run0]; decide
end Lb

end Equiv.Differences.D0045

