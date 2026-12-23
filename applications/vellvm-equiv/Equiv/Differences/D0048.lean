import Equiv.Whole.E3Examples

/-! # D-0048: memory exhaustion, the ¬E1 witness (DIFFERENCES.md)

Program: `%p = alloca i8, i64 2^47; ret i32 0`,
the reproducer `differences/D-0048.ll` (`alloca [2^47 x i8]`) with its `2^47` bytes written
as an element count, as in D-0036. The reproducer itself, which is in F3, has its own witness
`not_E1_frag` (section "In F3" below).

- **Vellvm** (`obs_d48`): Vellvm's memory is unbounded; `allocate_dtyp` has no size check and no
  out-of-memory path (Vellvm/Semantics/Implementations/Memory.lean:147-153), so the `alloca`
  succeeds and `@main` returns `i32 0`. Proved by `vstep` on Vellvm's own run (`runV`), with the
  allocation rewritten by the symbolic lemma `Equiv.Sim.VAlloc.allocate_dtyp_run` (the bytes are
  never materialised; D-0036 could not be evaluated for this reason). `vellvm -i` itself
  does not finish within 30 s (`alloca_count.vellvm-i.json`), since it builds the bytes.
- **LLVM2Lean** (`runL_d48`): no admissible address below `2^47` exists for `2^47` bytes, so the
  run ends in `oom`, at `Orc.zero`, evaluated in the kernel (`decide +kernel`); at every oracle the
  allocation itself is `oom` by `Equiv.Ops.PlaceOk.big_oom`, not needed here.
- **¬E1** (`not_E1`): at `Orc.zero` the ends are `ret 0` against `oom`, which do not agree, so E2
  fails, and E1 with it. D-0048 is both-allowed; inside F3..F6 the theorems exclude it by the run hypothesis MemBound.
-/

namespace Equiv.Differences.D0048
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
/-- alloca_count.ll, Vellvm's parse (the pinned `vellvm -i`, Vellvm `7f0610c`). -/
def d48P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0048/alloca_count.v.ast"
def d48V : VProg := vellvm_prog% "fixtures/d0048/alloca_count.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d48 : lower d48P = d48V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d48P, d48V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]


open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.EOU Vellvm.Semantics.MemoryBytes Equiv.Sim.VAlloc

/-- The alloca's element type, `i8` (its width `8` written as a binary positive). -/
abbrev bigT : dtyp := DTYPE_Base (DTYPE_I (xH.xO.xO.xO))

/-- `allocate_dtyp` of the `2^47` bytes, opaque so that `vstep` does not unfold it. -/
@[irreducible] def bigAlloc [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (a : _root_.N) :=
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP bigT (Npos (xH.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO)) a
theorem big_eq [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (a : _root_.N) :
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP bigT (Npos (xH.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO)) a = bigAlloc a := by unfold bigAlloc; rfl

theorem bigAlloc_run {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {Y : Type}
    (a : _root_.N) (k : ptr → memM Y) (m : memory) (s : Framestack) (f : Frame) (h : Heap) (p : provenance) :
    memM_interp (E := E) (memS_bind (bigAlloc a) k) (mkState (mkMemoryStack m (.Snoc s f) h) p) =
      memM_interp (k (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p))))
        (mkState (mkMemoryStack (allocMem bigT (Npos (xH.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO)) a m p) (.Snoc s ((allocPtrs bigT (Npos (xH.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO)) a m p).reverse ++ f)) h) (next_provenance p)) := by
  unfold bigAlloc; exact allocate_dtyp_run _ rfl _ a k m s f h p

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side**: the `alloca` of `2^47` bytes succeeds (no size check and no out-of-memory
path in `allocate_dtyp`; the allocation is taken symbolically through `VAlloc.allocate_dtyp_run`,
which never materialises the bytes), and `@main` returns `i32 0`. -/
theorem obs_d48 : ObsV (runV d48P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [↓ big_eq, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d48P] []))) = d48V from lower_d48, d48V]
  erw [bigAlloc_run]
  vstep [memM_interp_Mret, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d48P] []))) = d48V from lower_d48, d48V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, and_self]

section L
open LLVM2Lean FVM LLVM2Lean.IR

/-- alloca_count.ll, LLVM2Lean's front end. -/
def d48M : LLVM2Lean.IR.Module := ll_file% "fixtures/d0048/alloca_count.ll"

/-- A finished run of the fuelled driver that ended in `oom` with no output. -/
def quietOom : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done out (.error .oom, _), _) => out.isEmpty
  | _ => false

theorem quietOom_true {r : Exec.Halt Event MCfg MEnd × Unit} (h : quietOom r = true) :
    ∃ s, r = (.done #[] (.error .oom, s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | error oc =>
      cases oc <;> simp [quietOom] at h
      exact ⟨s, by rw [h]⟩
    | ok _ => simp [quietOom] at h
  | _ => simp [quietOom] at h

/-- LLVM2Lean's run of alloca_count.ll at `Orc.zero`, evaluated in the kernel: `oom`. -/
theorem d48_run0 : quietOom (Exec.run {} d48M (Exec.callSetup d48M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean's side**: the run of `@main` at `Orc.zero` ends in `oom`, with no output. -/
theorem runL_d48 : ObsL (runL d48M 0 (pure []) Orc.zero) = .fin {} .oom := by
  obtain ⟨s, hr⟩ := quietOom_true d48_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d48M 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d48 : startL d48M "alloca_count.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d48M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end L

open Equiv.Bridge (PtrMap)

/-- **E2 fails on alloca_count.ll**: at `Orc.zero` Vellvm returns `i32 0` and LLVM2Lean is `oom`. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d48P d48M "alloca_count.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d48] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_d48, runL_d48] at hA
  exact hA.2

/-- **E1 fails on alloca_count.ll** (D-0048, memory exhaustion, both-allowed): the D-0048 entry's
witness. The program is `fixtures/d0048/alloca_count.ll`, `alloca i8, i64 2^47`, the
same `2^47` bytes as the reproducer `differences/D-0048.ll`. That reproducer uses the array form
`alloca [2^47 x i8]`; this whole-program witness predates `not_E1_frag`, which is proved on the
reproducer itself (in F3). The first attempt at the array form timed out after 5 min, because of
how the folding constant wrote `2^47` (see the section "In F3"). -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d48P d48M "alloca_count.ll" :=
  fun h => not_E2 ι h.E2

/-! ## In F3: the reproducer `differences/D-0048.ll` itself

`%p = alloca [140737488355328 x i8], align 1; ret i32 0`. It is in F3 (`inF3_d48f`, kernel), so
`not_E1_frag` shows that the run hypothesis MemBound is needed inside F3, not only on whole
programs. The Vellvm side uses `VAlloc.allocate_dtyp_array_run`, the array case of
`allocate_dtyp_run`, for every length: the `2^47` bytes are never built. The array form's
`vstep` time-out comes from the folding constant, not from Vellvm's run: with a decimal `OfNat`
literal (`140737488355328 : N`), the `↓` rewrite's `isDefEq` against the program's
numeral times out; written as a binary positive (`bigArrT`), it matches at once (11 s). -/

/-- The reproducer, Vellvm's parse (`vellvm -i`, Vellvm `7f0610c`). -/
def d48fP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0048.v.ast"
def d48fV : VProg := vellvm_prog% "differences/D-0048.v.ast"

/-- **D-0048.ll is in F3**, by the kernel. -/
theorem inF3_d48f : Equiv.Fragment.InF3 d48fP := by decide +kernel

@[local simp] theorem t2d_Array (env) (sz t) :
    typ_to_dtyp env (TYPE_Array sz t) = DTYPE_Array false sz (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option maxRecDepth 10000 in
theorem lower_d48f : lower d48fP = d48fV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d48fP, d48fV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

/-- `[2^47 x i8]`, the length written as a binary positive (see the section's docstring). -/
abbrev bigArrT : dtyp := DTYPE_Array false (Npos (xH.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO.xO)) (DTYPE_Base (DTYPE_I (xH.xO.xO.xO)))

/-- `allocate_dtyp` of one `[2^47 x i8]`, opaque so that `vstep` does not unfold it. -/
@[irreducible] def bigArrAlloc [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (a : _root_.N) :=
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP bigArrT (Npos xH) a
theorem bigArr_eq [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (a : _root_.N) :
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP bigArrT (Npos xH) a = bigArrAlloc a := by unfold bigArrAlloc; rfl

theorem bigArrAlloc_run {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {Y : Type}
    (a : _root_.N) (k : ptr → memM Y) (m : memory) (s : Framestack) (f : Frame) (h : Heap) (p : provenance) :
    memM_interp (E := E) (memS_bind (bigArrAlloc a) k) (mkState (mkMemoryStack m (.Snoc s f) h) p) =
      memM_interp (k (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p))))
        (mkState (mkMemoryStack (allocMem bigArrT (Npos xH) a m p) (.Snoc s ((allocPtrs bigArrT (Npos xH) a m p).reverse ++ f)) h) (next_provenance p)) := by
  unfold bigArrAlloc; exact allocate_dtyp_array_run _ _ _ _ a k m s f h p

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Vellvm's side on D-0048.ll**: the `alloca [2^47 x i8]` succeeds and `@main` returns `i32 0`
(the allocation taken symbolically by `VAlloc.allocate_dtyp_array_run`). -/
theorem obs_d48f : ObsV (runV d48fP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [↓ bigArr_eq, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d48fP] []))) = d48fV from lower_d48f, d48fV]
  erw [bigArrAlloc_run]
  vstep [memM_interp_Mret, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d48fP] []))) = d48fV from lower_d48f, d48fV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, and_self]

section Lf
open LLVM2Lean FVM LLVM2Lean.IR

/-- D-0048.ll, LLVM2Lean's front end. -/
def d48fM : LLVM2Lean.IR.Module := ll_file% "differences/D-0048.ll"

/-- LLVM2Lean's run of D-0048.ll at `Orc.zero`, evaluated in the kernel: `oom`. -/
theorem d48f_run0 : quietOom (Exec.run {} d48fM (Exec.callSetup d48fM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean's side on D-0048.ll**: `oom` at `Orc.zero`, with no output. -/
theorem runL_d48f : ObsL (runL d48fM 0 (pure []) Orc.zero) = .fin {} .oom := by
  obtain ⟨s, hr⟩ := quietOom_true d48f_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d48fM 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d48f : startL d48fM "D-0048.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d48fM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end Lf

/-- **E2 fails on D-0048.ll**: at `Orc.zero` Vellvm returns `i32 0` and LLVM2Lean is `oom`. -/
theorem not_E2_frag (ι : PtrMap) : ¬ E2 ι d48fP d48fM "D-0048.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d48f] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_d48f, runL_d48f] at hA
  exact hA.2

/-- **E1 fails on D-0048.ll, a program in F3** (`inF3_d48f`): D-0048's witness inside the
fragments. Every F3..F6 theorem must therefore exclude it by a run hypothesis (MemBound); the
fragment alone does not. The reproducer itself, `alloca [2^47 x i8]`, not a count-form variant. -/
theorem not_E1_frag (ι : PtrMap) : ¬ E1 ι d48fP d48fM "D-0048.ll" :=
  fun h => not_E2_frag ι h.E2

end Equiv.Differences.D0048
