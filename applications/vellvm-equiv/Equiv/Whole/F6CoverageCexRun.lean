import Equiv.Whole.F6Mutations
import Equiv.Whole.F6CoverageCex
import Equiv.Whole.FreeF4Run
import Equiv.Whole.FnF4AggI64RunHypPtr0

/-!
# F6 coverage counterexamples: the run facts

`F6CoverageCex` shows that `null_load.ll` and `uaf_aligned.ll` are in F4, F5 and F6; this file
proves, on Vellvm's own run (`Reach6`, built from `runV`), that each fails one F6 run clause, so the
coverage statements `runHypF6_of_F4_stmt` / `runHypF6_of_F5_stmt` need `NoWildAccess p` and
`NoDanglingObs p` as premises:

* `not_noWildAccess_nullLoad` (`nullLoad_reach_bad`): after `malloc(4)`, `store` and `free`, the
  `load i32, ptr null` is reached; `null` is `Pointer.null`, whose provenance `nil_prov = some []`
  has no allocation id (`VPtr.aid? = none`), so `BadWild`.
* `not_noDanglingObs_uafAligned` (`uafAligned_reach_bad`): the same prefix, then `load i32, ptr %p`
  through the freed pointer; its id has no byte left in memory (`not_live_freeSt`), so
  `BadDangling`. The `free` step is `FreeF4Examples.free_step`; the freed id is not live because the
  `free` removes the block's bytes and every other byte has an id at most the entry's counter
  (`MainEntryF4.AidBound`, `AInv`'s second clause at `@main`'s call, kept over the varargs block by
  `aidBound_va`; `reach6_main0_entry_ab`).

`RunHypF4` on these runs is not proved here. Standard axioms only.
-/

namespace Equiv.Whole.F6CoverageCexRun
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Syntax.TypToDtyp Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.Traversal Vellvm.Numeric
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6CoverageCex
open Equiv.Whole.GlueF4 (GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `data/f6-cov/null_load.ll` -/

def nullLoadV : VProg := vellvm_prog% "data/f6-cov/null_load.ll.v.ast"
def nullLoadM : LLVM2Lean.IR.Module := ll_file% "data/f6-cov/null_load.ll"

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_nullLoad : lower nullLoadP = nullLoadV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs nullLoadP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs nullLoadP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs nullLoadP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs nullLoadP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, nullLoadP, nullLoadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

/-! ## `data/f6-cov/uaf_aligned.ll` -/

def uafAlignedV : VProg := vellvm_prog% "data/f6-cov/uaf_aligned.ll.v.ast"
def uafAlignedM : LLVM2Lean.IR.Module := ll_file% "data/f6-cov/uaf_aligned.ll"

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_uafAligned : lower uafAlignedP = uafAlignedV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs uafAlignedP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs uafAlignedP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs uafAlignedP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs uafAlignedP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, uafAlignedP, uafAlignedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]


/-! ## Shared steps: `%p = malloc(4); store i32 9, ptr %p; free(%p)` -/

section run
open Equiv.Sim.Call
open Equiv.Whole.RunHypF3Reach (ptrT i32 al4 store_step store_base hal4)
open Equiv.Whole.F6Mutations (mallocE pId c4 vstep6_instr Reach6.steps runsTo_intrCall intr_malloc_run
  baseBytes store_base_eq)
open Equiv.Whole.FreeF4Examples (freeE freeI free_step logAfter_free ptrv)

abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev vId : raw_id := Name (string% "v")
abbrev c9 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9))

abbrev dv4 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 4))
theorem atom_c4 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c4 = some dv4 := by
  with_unfolding_all rfl

/-- `%p = call ptr @malloc(i64 4)`. -/
abbrev mallocI4 (m : List (metadata dtyp)) : VInstrT :=
  ((IId pId, INSTR_Call (ptrT, mallocE) [((i64, c4), [])] [] []), m)
/-- `store i32 9, ptr %p, align 4`. -/
abbrev storeI (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (i32, c9) (ptrT, EXP_Ident (ID_Local pId)) [al4]), m)

abbrev bytes4 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64 4)))

theorem bytes4_len : bytes4.length = 4 := by
  show (generate_num_poison_bytes _).length = 4
  rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide

abbrev nk (st : FusedS) : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory 8
abbrev np (st : FusedS) : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance
/-- The state after `%p = malloc(4)`. -/
abbrev mallocSt (st : FusedS) : FusedS :=
  callWrite (IId pId) (ptrv (nk st) (np st))
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np st } (np st) (nk st) bytes4, st.2)

theorem malloc4_step (F : FTab) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) :
    RunsTo F (denote_instr (mallocI4 m) va) st () (mallocSt st) :=
  runsTo_intrCall F (IId pId) ptrT (string% "malloc") [((i64, c4), [])] m va .Intr_malloc
    Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm st [dv4]
    (by simp only [List.mapM_cons, List.mapM_nil, atom_c4]; rfl) _ _ (intr_malloc_run _ _ _ _ _ _)

theorem logAfter_malloc4 (F : FTab) (m : List (metadata dtyp)) (s s' : FusedS)
    (log : N → Option LogE) (base : Z) (aid : N) (hx : Maps.lookup pId (locals s') = some (ptrv base aid)) :
    GlueF4.logAfterLib F (mallocI4 m) s s' log
      (fun a => if a = aid then some ⟨base, Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 4))),
        GlueF4.mallocAlign⟩ else log a) := by
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib
  simp only
  rw [if_pos hM]
  exact ⟨dv4, _, _, base, aid, fun r _ k => VRun_atom r _ _ k _ _ (atom_c4 _), rfl, hx, rfl, rfl⟩

/-- The state after `store i32 9, ptr %p` at `mallocSt st`. -/
abbrev storeSt (st : FusedS) (dv : dvalue_base) : FusedS :=
  (Equiv.Ops.VState.setMem (mallocSt st).1 (Equiv.Ops.setRange (Equiv.Ops.memV (mallocSt st).1) (np st)
    (nk st).toInt (baseBytes (DTYPE_I 32) dv)), (mallocSt st).2)

/-- The pointers of `%p`'s heap root after `%p = malloc(4)`. -/
abbrev blk (st : FusedS) : List Equiv.Bridge.VPtr :=
  (Equiv.Bridge.allocPtrs (np st) (nk st) bytes4.length).reverse ++
    (Vellvm.Utils.IntMaps.lookup (nk st) (Equiv.Ops.heapV st.1)).getD []

/-- The state after `free(%p)`. -/
abbrev freeSt (st : FusedS) (dv : dvalue_base) : FusedS :=
  (Equiv.Ops.VState.freeHeap (storeSt st dv).1 (nk st) (blk st), (storeSt st dv).2)

theorem hp_malloc (st : FusedS) : Maps.lookup pId (locals (mallocSt st)) = some (ptrv (nk st) (np st)) :=
  Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- **The prefix `%p = malloc(4); store i32 9, ptr %p; free(%p)` runs** from a `Reach6` position
at its head, to the position at the instruction after the `free`. -/
theorem prefix_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    {m1 m2 m3 : List (metadata dtyp)} {c : code dtyp}
    (hxc : x.top.code = mallocI4 m1 :: storeI m2 :: freeI 1 m3 :: c)
    (hm1 : metadata_range m1 = none) (hm3 : metadata_range m3 = none) :
    ∃ dv log', Reach6 p F ⟨{ x.top with code := c }, x.callers, freeSt x.st dv, log'⟩ := by
  let st := x.st
  -- 1. `%p = malloc(4)`
  have r1 : RunsTo F _ st () (mallocSt st) := malloc4_step F m1 hm1 x.top.va st
  let log1 : N → Option LogE := fun a => if a = np st then some ⟨nk st, Z.to_N (dvalue_base_int_unsigned
    (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 4))), GlueF4.mallocAlign⟩ else x.log a
  have st1 : VStep6 (lower p) F x ⟨{ x.top with code := storeI m2 :: freeI 1 m3 :: c }, x.callers,
      mallocSt st, log1⟩ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers st _ x.log _ (string% "malloc") hxc rfl r1
      (logAfter_malloc4 F m1 st _ x.log (nk st) (np st) (hp_malloc st)),
      GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
  -- 2. `store i32 9, ptr %p, align 4`
  obtain ⟨dv9, hv9⟩ : ∃ dv, atomVal (locals (mallocSt st)) (some i32) c9 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hdvd : (4:Int) ∣ (nk st).toInt :=
    Int.dvd_trans (by decide) (Equiv.Whole.RunHypF3frExamples.nk_dvd8 _)
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (mallocSt st).1) (Z.ofInt ((nk st).toInt + i)) =
        some (mb, some (np st)) := by
    intro i hi
    have h4 := Equiv.Whole.RunHypF3Reach.ss_i32
    exact ⟨_, Equiv.Bridge.read_allocHeap_in { st.1 with state_provenance := np st } (np st) (nk st) bytes4 i
      (by rw [bytes4_len]; omega)⟩
  have hst := store_base_eq (DTYPE_I 32) dv9 (mallocSt st).1 (nk st) (np st) hown
  have hrunS : RunsTo F (denote_instr (storeI m2) x.top.va) (mallocSt st) () (storeSt st dv9) :=
    store_step F 0 i32 ptrT c9 (EXP_Ident (ID_Local pId)) [al4] m2 x.top.va (mallocSt st) _
      (nk st, some [np st]) _ hv9 (by simp only [atomVal, hp_malloc]) (hal4 (nk st) (np st) hdvd) hst
  have st2 := vstep6_instr (q := lower p) { x.top with code := storeI m2 :: freeI 1 m3 :: c } _
    (freeI 1 m3 :: c) x.callers (mallocSt st) (storeSt st dv9) log1 log1 rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  -- 3. `free(%p)`
  have h0 : (nk st).toInt ≠ 0 := Int.ne_of_gt (Equiv.Sim.VMainF1.next_key_pos _ _)
  have hl : Vellvm.Utils.IntMaps.lookup (nk st) (Equiv.Ops.heapV (storeSt st dv9).1) = some (blk st) := by
    show Vellvm.Utils.IntMaps.lookup (nk st) (Memory_stack_heap (state_memory_stack
      (Equiv.Bridge.VState.allocHeap _ (np st) (nk st) bytes4))) = _
    rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2, if_pos ⟨rfl, by rw [bytes4_len]; decide⟩]
  have r3 : RunsTo F _ (storeSt st dv9) () (freeSt st dv9) :=
    free_step F 1 m3 hm3 x.top.va (storeSt st dv9) (nk st) _ (hp_malloc st) h0 _ hl
  have st3 : VStep6 (lower p) F ⟨{ x.top with code := freeI 1 m3 :: c }, x.callers, storeSt st dv9, log1⟩
      ⟨{ x.top with code := c }, x.callers, freeSt st dv9, log1⟩ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr _ _ _ x.callers _ _ log1 _ (string% "free") rfl rfl r3
      (logAfter_free _ _ _ _ _ _), GlueF4.LibHeadOK.of_intr (n := string% "free") rfl rfl⟩, rfl⟩
  exact ⟨dv9, log1, Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))⟩

/-- The load at the end of both programs' common prefix. -/
abbrev loadI (e : exp dtyp) (m : List (metadata dtyp)) : VInstrT :=
  ((IId vId, INSTR_Load i32 (ptrT, e) [al4]), m)

/-! ## `null_load.ll` -/

set_option maxRecDepth 100000 in
theorem modF4_nullLoad : Equiv.Ops.MemInvInitF4.ModF4 (lower nullLoadP) nullLoadM where
  globals := by rw [lower_nullLoad]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_nullLoad]; decide +kernel
  nodup := by rw [lower_nullLoad]; decide +kernel
  noKernel := by decide +kernel

def nlDf : definition dtyp (cfg dtyp) := nullLoadV.m_definitions[0]!
def nlB0 : block dtyp := (blks (df_instrs nlDf))[0]!

set_option maxRecDepth 10000 in
theorem nl_facts : nullLoadV.m_definitions = [nlDf] ∧ nullLoadV.m_globals = [] ∧
    RM.find (init (df_instrs nlDf)) (ocfg_map (blks (df_instrs nlDf))) = some nlB0 ∧
    df_args nlDf = [] ∧
    ∃ m1 m2 m3 m4 c, nlB0.blk_code = mallocI4 m1 :: storeI m2 :: freeI 1 m3 :: loadI EXP_Null m4 :: c ∧
      metadata_range m1 = none ∧ metadata_range m3 = none := by
  refine ⟨by unfold nlDf nullLoadV; rfl, rfl, rfl, by unfold nlDf nullLoadV; rfl, _, _, _, _, _, rfl, ?_, ?_⟩ <;>
    with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **`null_load.ll` reaches a `BadWild`**: on Vellvm's run, after `malloc`, `store` and `free`,
the `load i32, ptr null` is reached, and `null` evaluates to `Pointer.null`, whose provenance
`nil_prov = some []` has no allocation id (`VPtr.aid? = none`). -/
theorem nullLoad_reach_bad : ∃ F x, Reach6 nullLoadP F x ∧ BadWild F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, c, hcode, hm1, hm3⟩ := nl_facts
  obtain ⟨F, x, hR, hx, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry nullLoadP nullLoadM nlDf nlB0
    modF4_nullLoad (by rw [lower_nullLoad]; decide +kernel) (by rw [lower_nullLoad]; decide +kernel)
    (by rw [lower_nullLoad, hgl]; decide) (by rw [lower_nullLoad, hgl]; decide)
    (by rw [lower_nullLoad, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold nlDf nullLoadV; rfl) hargs hfind
  obtain ⟨dv, log', hR'⟩ := prefix_reach hR (by rw [hx, hcode]) hm1 hm3
  refine ⟨F, _, hR', (ptrT, EXP_Null), Vellvm.Semantics.Interfaces.Pointer.null, ?_, ?_, rfl⟩
  · simp [headAccessOps, headAccess, GlueF4.headMemIntr]
  · intro T O r _ k
    rw [Equiv.Sim.AtomF3.denote_exp'_nullT, bind_ret_l]; exact .refl _

/-- **`null_load.ll` fails `NoWildAccess`** (`nullLoad_reach_bad`), though it is in F4, F5 and F6. -/
theorem not_noWildAccess_nullLoad : ¬ NoWildAccess nullLoadP := fun h =>
  let ⟨F, x, hR, hB⟩ := nullLoad_reach_bad
  h F x hR hB

/-! ## The entry with `AidBound` -/

/-- **The varargs block keeps `AidBound`**: the `alloca` takes the fresh id `provenance + 1` and
bumps the counter to it, and the `store` keeps the counter. -/
theorem aidBound_va {σ σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr} (pa : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hAB : Equiv.Ops.MainEntryF4.AidBound σ)
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 = Ret (σ2, ())) :
    Equiv.Ops.MainEntryF4.AidBound σ2 := by
  obtain ⟨hkeep, hnew⟩ := Equiv.Whole.F6Mutations.ownPres_va pa hA hS
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  injection hva with hva
  injection hva with hva
  subst hva
  have hp2 := Equiv.Whole.FnF4AggI64RunHypPtr0.store_prov _ _ _ _ _ hS'
  have hp1 : σ1.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance := by
    rw [← hσ1]; rfl
  have hprov : (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance).toNat =
      σ.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  intro z mb a hz
  rw [hp2, hp1, hprov]
  cases h0 : read_byte_raw_mem (Equiv.Ops.memV σ) z with
  | none => have := hnew z mb a hz h0; omega
  | some b =>
    have h2 := hkeep z b h0
    rw [hz] at h2
    obtain ⟨b1, b2⟩ := b
    simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    have := hAB z b1 a h0; omega

/-- **`F6Mutations.reach6_main0_entry`, with `AidBound`** at the reached entry (`AInv`'s second
clause at `@main`'s call, carried over the varargs block by `aidBound_va`). -/
theorem reach6_main0_entry_ab (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ Equiv.Ops.MainEntryF4.AidBound x.st.1 := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, -⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl, aidBound_va _ hAB hal' hst⟩

theorem baseBytes_i32_len (dv : dvalue_base) : (baseBytes (DTYPE_I 32) dv).length = 4 := by
  simp only [baseBytes, List.length_map, List.length_range]
  decide +kernel

/-- **After `malloc(4); store; free`, the freed id is not live**: a byte at an address of the
freed block was removed by the `free`; a byte elsewhere is a byte of the entry memory `st`, whose
ids are at most `st`'s counter (`AidBound`), below the fresh id `np st`. -/
theorem not_live_freeSt (st : FusedS) (dv : dvalue_base) (hAB : Equiv.Ops.MainEntryF4.AidBound st.1) :
    ¬ VLiveAid (freeSt st dv).1 (np st) := by
  rintro ⟨a, mb, h⟩
  change read_byte_raw_mem (free_block_memory (blk st) (Equiv.Ops.memV (storeSt st dv).1)) a = _ at h
  rw [Equiv.Ops.read_free_block_memory] at h
  split at h
  · cases h
  rename_i hq
  have hin : ¬ ((nk st).toInt ≤ a.toInt ∧ a.toInt < (nk st).toInt + 4) := by
    intro hin
    apply hq
    refine ⟨(a, some [np st]), List.mem_append_left _ (List.mem_reverse.2 ?_), rfl⟩
    refine Equiv.Bridge.mem_allocPtrs.2 ⟨(a.toInt - (nk st).toInt).toNat, by rw [bytes4_len]; omega, ?_⟩
    refine Prod.ext (Equiv.Bridge.Num.Z_toInt_inj ?_) rfl
    simp only [Z.toInt_ofInt]; omega
  change read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) a = _ at h
  rw [Equiv.Ops.find_setRange, dif_neg (by rw [baseBytes_i32_len]; exact_mod_cast hin)] at h
  change read_byte_raw_mem (Memory_stack_memory (state_memory_stack
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np st } (np st) (nk st) bytes4))) a = _ at h
  rw [Equiv.Bridge.read_allocHeap_out] at h
  · have := hAB a mb (np st) h
    have h2 : (np st).toNat > st.1.state_provenance.toNat :=
      Equiv.Ops.next_provenance_toNat_gt st.1.state_provenance
    omega
  · intro j hj hja
    rw [bytes4_len] at hj
    subst hja
    exact hin (by simp only [Z.toInt_ofInt]; omega)


/-! ## `uaf_aligned.ll` -/

set_option maxRecDepth 100000 in
theorem modF4_uafAligned : Equiv.Ops.MemInvInitF4.ModF4 (lower uafAlignedP) uafAlignedM where
  globals := by rw [lower_uafAligned]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_uafAligned]; decide +kernel
  nodup := by rw [lower_uafAligned]; decide +kernel
  noKernel := by decide +kernel

def uaDf : definition dtyp (cfg dtyp) := uafAlignedV.m_definitions[0]!
def uaB0 : block dtyp := (blks (df_instrs uaDf))[0]!

set_option maxRecDepth 10000 in
theorem ua_facts : uafAlignedV.m_definitions = [uaDf] ∧ uafAlignedV.m_globals = [] ∧
    RM.find (init (df_instrs uaDf)) (ocfg_map (blks (df_instrs uaDf))) = some uaB0 ∧
    df_args uaDf = [] ∧
    ∃ m1 m2 m3 m4 c, uaB0.blk_code =
      mallocI4 m1 :: storeI m2 :: freeI 1 m3 :: loadI (EXP_Ident (ID_Local pId)) m4 :: c ∧
      metadata_range m1 = none ∧ metadata_range m3 = none := by
  refine ⟨by unfold uaDf uafAlignedV; rfl, rfl, rfl, by unfold uaDf uafAlignedV; rfl, _, _, _, _, _, rfl, ?_, ?_⟩ <;>
    with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **`uaf_aligned.ll` reaches a `BadDangling`**: on Vellvm's run, after `%p = malloc(4)`, the
`store` and `free(%p)`, the `load i32, ptr %p` is reached; `%p` evaluates to the pointer of the
freed block, whose id has no byte left in memory (`not_live_freeSt`, from `AidBound` at the
entry). -/
theorem uafAligned_reach_bad : ∃ F x, Reach6 uafAlignedP F x ∧ BadDangling F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, c, hcode, hm1, hm3⟩ := ua_facts
  obtain ⟨F, x, hR, hx, hAB⟩ := reach6_main0_entry_ab uafAlignedP uafAlignedM uaDf uaB0
    modF4_uafAligned (by rw [lower_uafAligned]; decide +kernel) (by rw [lower_uafAligned]; decide +kernel)
    (by rw [lower_uafAligned, hgl]; decide) (by rw [lower_uafAligned, hgl]; decide)
    (by rw [lower_uafAligned, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uaDf uafAlignedV; rfl) hargs hfind
  obtain ⟨dv, log', hR'⟩ := prefix_reach hR (by rw [hx, hcode]) hm1 hm3
  refine ⟨F, _, hR', (ptrT, EXP_Ident (ID_Local pId)), ptrv (nk x.st) (np x.st), nk x.st, np x.st,
    ?_, ?_, rfl, not_live_freeSt x.st dv hAB⟩
  · simp [headAccessOps, headAccess, GlueF4.headMemIntr]
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal]; exact hp_malloc x.st)

/-- **`uaf_aligned.ll` fails `NoDanglingObs`** (`uafAligned_reach_bad`), though it is in F4, F5
and F6. -/
theorem not_noDanglingObs_uafAligned : ¬ NoDanglingObs uafAlignedP := fun h =>
  let ⟨F, x, hR, hB⟩ := uafAligned_reach_bad
  h F x hR hB

end run

end Equiv.Whole.F6CoverageCexRun
