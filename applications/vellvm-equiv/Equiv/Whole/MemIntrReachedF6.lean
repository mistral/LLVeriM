import Equiv.Whole.LdstReachedF6
import Equiv.Whole.WildPairsF6Reached
import Equiv.Corr.MemIntrCall
import Equiv.Whole.EntryF6VEntry

/-!
# The memory-intrinsic class at a reached wildcard store

This file covers a reached whole-program state for `MemIntrSim6.memIntr_sim6EW` at
`wild := true` on `g7w_memcpy.ll` (`fixtures/f6-g7/`, the all-premise G7 probe):

```
@gd = global ptr null
%a = alloca i32, align 4
%s = alloca ptr, align 8
%x = ptrtoint ptr %a to i64
%p = inttoptr i64 %x to ptr
store ptr %p, ptr %s, align 8
call void @llvm.memcpy.p0.p0.i64(ptr @gd, ptr %s, i64 8, i1 false)   ; <- the reached position
```

`g7w_memcpy_reached` runs Vellvm's own run (`Reach6`, from `runV g7wP`) through the two `alloca`s,
the `ptrtoint`, the `inttoptr` and the `store`, up to the `memcpy` (the same five steps as
`LdstReachedF6.g7_store_reached`). There:

* the site is a memory-intrinsic call that `memIntr_sim6EW`'s `hok` admits
  (`memIntrCallOk … = true`), and its source `%s` holds 8 `BYTE_Pointer (A, none) i` bytes owned by
  `%s`'s allocation id `said`, the 8 wildcard cells the copy moves;
* **`hM`'s lock at `true` holds** (`LockF6 μ σ m true`) for every `μ` mapping `said` to `(b, sa)`
  whose other mapped ids own no `BYTE_Pointer` byte, and every well-formed `m` whose block `b` holds
  `A`'s address bits as `.bits` (what LLVM2Lean's store of a `.noprov` writes);
* **`hE`'s pairing clause at `true` holds** for `%p = (A, none)` against `.noprov` (`noprovWild`).

Mutations:
* **the flag at `false`**: `LockF6 μ σ m` (`wild := false`) fails at every `μ` mapping `said` and
  every `m` (`PtrBytesOk false` asks `p.2 ≠ none`);
* **a null-block `.val` facing**: if LLVM2Lean's `%s` block holds fragments (the encoding of a `.val`,
  e.g. the null block's `⟨0, A, []⟩` that `PtrRel.nullBlockWild` relates to `(A, none)`), then
  `LockF6 … true` fails (a wildcard byte must face `.bits`); and `%p` against the null block's `.val`
  is in `EnvRel` but not in `EnvRel6 true`.

These are `memIntr_sim6EW`'s `wild`-dependent premises at this site: `hE : EnvRel6 wild`'s pairing
clause, `hM : MemF6 … wild`'s `lock` and `hL0 : LocalsLive6 … wild`'s `NoprovOk6` half (`True` at
`true`). Its other premises do not mention `wild`.

Scope (as in `LdstReachedF6`): the Vellvm state is reached. LLVM2Lean's memory
`m`, the map `μ` and the environment `ρ` are quantified, not reached. A reached `R_F6 … true` at the
site is left open: it needs the store step at `true` (`storeStep6W`), `RunHypF6 g7w_memcpy` and a
run driver for `R_F6`. No shared statement changes. Standard axioms only.
-/

namespace Equiv.Whole.MemIntrReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `fixtures/f6-g7/g7w_memcpy.ll` -/

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I

def g7wP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-g7/g7w_memcpy.v.ast"
def g7wV : VProg := vellvm_prog% "fixtures/f6-g7/g7w_memcpy.v.ast"
def g7wM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-g7/g7w_memcpy.ll"
theorem inF6_g7w : Equiv.Fragment.InF6 g7wP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_g7w : lower g7wP = g7wV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs g7wP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs g7wP) = some ([], [[], [], [], []]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs g7wP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g7wP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, g7wP, g7wV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_g7w : CorrP g7wP g7wM :=
  ⟨lower_g7w ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

section run
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8 vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6CoverageCexRun (i64 reach6_main0_entry_ab)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS nkS npS szT allocSt storePSt alloca_reach storeP_reach
  read_allocSt_in read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.LdstReachedF6 (aId aidBound_allocSt baseBytes_len_8)

/-- **`F6CoverageCexRun.reach6_main0_entry_ab` at F6's entry** (pointer-typed globals admitted):
`EntryF6VEntry.interpreter_main_entry_runs6` in place of `interpreter_main_entry_F4_pre`, with the
pins `entryPin4_F6`/`genvPin_F6` and `AidBound` from `AInv`'s second clause, carried over the
varargs block by `aidBound_va`. Its premises are those of an `InF6` program with `CorrP`. -/
theorem reach6_main0_entry_ab6 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ Equiv.Ops.MainEntryF4.AidBound x.st.1 := by
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 hp
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp
  have hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp g hg).2
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  obtain ⟨F, fv, a, s0, h1, hfv, -, -, -, -, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, -⟩, s1, ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [p] []) (lower p) df rfl hba hnd
      (Equiv.Whole.HniFX.hni_of_F6 p hp) hal hv hgi hmain hn
  obtain ⟨s1', ra'⟩ := Equiv.Ops.MemInvInitF4.main_args_val
  obtain ⟨rfl, rfl⟩ := Equiv.Ops.MemInvInitF4.TopRet_det ra' ra
  have hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0 := ⟨s1', _, ra, rb⟩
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
  have hG : Equiv.Whole.GlueF4.GenvPin (lower p) s0 :=
    Equiv.Whole.EntryF6VEntryPin.genvPin_F6 hnd hal hv hgi hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _,
      .inr ⟨Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl, Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB hal' hst⟩

def g7wDf : definition dtyp (cfg dtyp) := g7wV.m_definitions[0]!
def g7wB0 : block dtyp := (blks (df_instrs g7wDf))[0]!

abbrev gdId : raw_id := Name (string% "gd")
/-- The arguments of `call void @llvm.memcpy.p0.p0.i64(ptr @gd, ptr %s, i64 8, i1 false)`. -/
abbrev cpArgsW : List ((dtyp × exp dtyp) × List param_attr) :=
  [((ptrT, EXP_Ident (ID_Global gdId)), []), ((ptrT, locE sId), []), ((i64, c8), []),
    ((i1, EXP_Bool false), [])]
/-- The `memcpy` site. -/
abbrev cpI : instr_id × instr dtyp :=
  (IVoid 1, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS))) cpArgsW [] [])

/-- `memIntr_sim6EW`'s `hok` holds at the site. -/
theorem memIntrCallOk_cpI : Equiv.Corr.memIntrCallOk cpI = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem g7w_facts : g7wV.m_definitions = [g7wDf] ∧
    RM.find (init (df_instrs g7wDf)) (ocfg_map (blks (df_instrs g7wDf))) = some g7wB0 ∧
    df_args g7wDf = [] ∧
    ∃ m1 m2 m3 m4 m5 m6 c, g7wB0.blk_code =
      ((IId aId, INSTR_Alloca i32 [al4]), m1) ::
      ((IId sId, INSTR_Alloca ptrT [al8]), m2) ::
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4) ::
      ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5) ::
      (cpI, m6) :: c := by
  exact ⟨by unfold g7wDf g7wV; rfl, rfl, by unfold g7wDf g7wV; rfl, _, _, _, _, _, _, _, rfl⟩

/-- **`g7w_memcpy.ll` reaches its `memcpy` with a wildcard pointer stored in the source.** On
Vellvm's run, at `call void @llvm.memcpy(ptr @gd, ptr %s, i64 8, i1 false)` (the site `cpI`, which
`memIntr_sim6EW`'s `hok` admits by `memIntrCallOk_cpI`): `%p` is the wildcard pointer `(A, none)`, `%s`
is `(sa, some [said])`, and `%s`'s 8 bytes (the bytes the copy reads) are `%p`'s `BYTE_Pointer` bytes
owned by `said`. `LockF6 … true` (`hM`'s lock at `true`) holds there for every `μ` mapping `said` to
`(b, sa)` whose other mapped ids own no `BYTE_Pointer` byte, and every well-formed `m` whose block `b`
holds `A`'s address bits; `LockF6 … false` fails for every `μ` mapping `said` and every `m`. -/
theorem g7w_memcpy_reached : ∃ (F : FTab) (x : VPos) (A sa : Z) (said : N),
    Reach6 g7wP F x ∧
    (∃ md c, x.top.code = (cpI, md) :: c) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))) ∧
    (∀ i : Nat, i < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (sa.toInt + i)) =
      some (BYTE_Pointer (A, none) (N.ofNat i), some said)) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV x.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ x.st.1 m true) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf said = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ x.st.1 m) := by
  obtain ⟨hdf, hfind, hargs, m1, m2, m3, m4, m5, m6, c, hcode⟩ := g7w_facts
  obtain ⟨F, x, hR, hx, hAB⟩ := reach6_main0_entry_ab6 g7wP g7wM g7wDf g7wB0 inF6_g7w corrP_g7w
    (by rw [lower_g7w, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7wDf g7wV; rfl) hargs hfind
  rw [hcode] at hx
  have s8 : szT ptrT = 8 := by decide +kernel
  -- the two `alloca`s
  obtain ⟨l1, hR1⟩ := alloca_reach hR aId i32 [al4] 4 m1 _ hx rfl rfl rfl
  obtain ⟨l2, hR2⟩ := alloca_reach hR1 sId ptrT [al8] 8 m2 _ rfl rfl rfl rfl
  have hAB1 := aidBound_allocSt x.st aId i32 4 hAB
  generalize hst1 : allocSt x.st aId i32 4 = st1 at hR1 hR2 hAB1
  generalize hst2 : allocSt st1 sId ptrT 8 = st2 at hR2
  have hla : Maps.lookup aId (locals st2) = some (DVALUE_Base (DVALUE_Pointer (nkS x.st 4, some [npS x.st]))) := by
    rw [← hst2, ← hst1]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_eq]
  -- `%x = ptrtoint ptr %a to i64`
  obtain ⟨i, r3⟩ := ptrtoint_local_step F xId aId m3 x.top.va st2 _ hla
  let s3 := withLocals st2 (Maps.add xId (DVALUE_Base (DVALUE_I 64 i)) (locals st2))
  have hR3 : Reach6 g7wP F ⟨{ x.top with code := _ }, x.callers, s3, l2⟩ :=
    Reach6.steps hR2 (.step (vstep6_instr (q := lower g7wP) _ _ _ x.callers st2 s3 l2 l2 rfl rfl r3 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%p = inttoptr i64 %x to ptr`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let s4 := withLocals s3 (Maps.add pId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals s3))
  have hR4 : Reach6 g7wP F ⟨{ x.top with code := _ }, x.callers, s4, l2⟩ :=
    Reach6.steps hR3 (.step (vstep6_instr (q := lower g7wP) _ _ _ x.callers s3 s4 l2 l2 rfl rfl
      (inttoptr_step F pId (locE xId) m4 x.top.va s3 i (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)) rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `store ptr %p, ptr %s`
  have hlp : Maps.lookup pId (locals s4) = some (DVALUE_Base (DVALUE_Pointer (A, none))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hls : Maps.lookup sId (locals s4) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    show Maps.lookup sId (Maps.add pId _ (Maps.add xId _ (locals st2))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), ← hst2]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_eq]
  have hown : ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s4.1)
      (Z.ofInt ((nkS st1 8).toInt + j)) = some (mb, some (npS st1)) := by
    intro j hj
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st2.1) _ = _
    rw [← hst2]; exact read_allocSt_in st1 sId ptrT 8 j (by rw [s8]; exact hj)
  have hR5 := storeP_reach hR4 0 pId sId m5 _ rfl (A, none) _ _ hlp hls
    (Equiv.Whole.RunHypF3frExamples.nk_dvd8 _) hown
  generalize hst5 : storePSt s4 (nkS st1 8) (npS st1) (A, none) = st5 at hR5
  have hl5 : locals st5 = locals s4 := by rw [← hst5]; rfl
  have hs5 : ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV st5.1) (Z.ofInt ((nkS st1 8).toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some (npS st1)) := by
    intro j hj
    rw [← hst5, read_setRange_in _ _ _ _ j (by rw [baseBytes_ptr_len]; exact hj), baseBytes_ptr_get]
  -- every byte of `%s`'s allocation at `st5` is `%p`'s byte at its offset
  have hkey : ∀ z p k, read_byte_raw_mem (Equiv.Ops.memV st5.1) z = some (BYTE_Pointer p k, some (npS st1)) →
      (nkS st1 8).toInt ≤ z.toInt ∧ z.toInt < (nkS st1 8).toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - (nkS st1 8).toInt).toNat := by
    intro z p k h
    rw [← hst5] at h
    change read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) z = _ at h
    rw [Equiv.Ops.find_setRange] at h
    split at h
    · rename_i hin
      rw [baseBytes_len_8] at hin
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [baseBytes_ptr_get] at h
      injection h.1 with e1 e2
      exact ⟨hin.1, hin.2, e1.symm, e2.symm⟩
    · rename_i hout
      rw [baseBytes_len_8] at hout
      change read_byte_raw_mem (Equiv.Ops.memV st2.1) z = _ at h
      rw [← hst2] at h
      change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _ at h
      rw [Equiv.Ops.MainEntryF4.read_alloc] at h
      split at h
      · rename_i hin
        rw [Equiv.Ops.MainEntryF4.alloc_bytes_len] at hin
        have hlen : (Vellvm.Utils.ListUtil.concat_acc
            (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes ptrT))).length = 8 := by decide +kernel
        have hk : (nkS st1 8).toInt = (Vellvm.Semantics.Handlers.next_key_with_alignment
            st1.fst.state_memory_stack.Memory_stack_memory 8).toInt := rfl
        have hsz : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := s8
        omega
      · have h1 := hAB1 z _ _ h
        have h2 := Equiv.Ops.next_provenance_toNat_gt st1.1.state_provenance
        exact absurd h1 (by simp only [npS] at h2 ⊢; omega)
  have hA : Equiv.Bridge.InRange64 (A, none) := Equiv.Bridge.Int.unsigned_range 64 i
  refine ⟨F, _, A, nkS st1 8, npS st1, hR5, ⟨m6, c, rfl⟩, hl5 ▸ hlp, hl5 ▸ hls, hs5, ?_, ?_⟩
  · intro μ m b hμ hoth hw hm
    have hsaid : ∀ z p k aid e, read_byte_raw_mem (Equiv.Ops.memV st5.1) z = some (BYTE_Pointer p k, some aid) →
        μ.ι.blockOf aid = some e → aid = npS st1 ∧ e = (b, nkS st1 8) := by
      intro z p k aid e h he
      by_cases hs : aid = npS st1
      · subst hs; rw [hμ] at he; exact ⟨rfl, (Option.some.inj he).symm⟩
      · exact absurd h (hoth aid e z p k he hs)
    refine ⟨fun z p k aid e h he => ?_, Equiv.Ops.FragsIn.of_wf hw, fun z p k aid b' base kk h he _ _ => ?_⟩
    · obtain ⟨rfl, -⟩ := hsaid z p k aid e h he
      obtain ⟨-, -, rfl, -⟩ := hkey z p k h
      exact hA
    · obtain ⟨rfl, he'⟩ := hsaid z p k aid _ h he
      cases he'
      obtain ⟨h1, h2, rfl, rfl⟩ := hkey z p k h
      refine ⟨fun hn => absurd rfl hn, fun _ => ?_⟩
      rw [Equiv.Bridge.Num.N_toNat_ofNat]
      exact hm _ (by omega)
  · intro μ m e he hL
    exact (hL.1 _ (A, none) _ _ e (hs5 0 (by decide)) he).2 rfl


/-- **Null-block mutation on the memory side**: if LLVM2Lean's block facing `%s` holds a fragment at
one of the 8 copied offsets (how a stored `.val` pointer is encoded, e.g. the null block's
`⟨0, A, []⟩` that `PtrRel.nullBlockWild` relates to `(A, none)`), then `LockF6 … true` fails: a
wildcard byte `BYTE_Pointer (A, none) i` must face `.bits`, never `.frag`. -/
theorem not_lockF6_true_of_frag {σ : Equiv.Bridge.VState} {A sa : Z} {said : N}
    (hs : ∀ i : Nat, i < 8 → read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (sa.toInt + i)) =
      some (BYTE_Pointer (A, none) (N.ofNat i), some said))
    (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId) (k : LLVM2Lean.IR.BlockMeta)
    (hμ : μ.ι.blockOf said = some (b, sa)) (hk : m.meta? b = some k) (hlive : k.live = .alive)
    (i : Nat) (hi : i < 8) (q : LLVM2Lean.IR.Ptr) (j : Fin 8) (as : _)
    (hfr : m.byteAt b i = .frag q j as) : ¬ Equiv.Whole.RelF6.LockF6 μ σ m true := by
  intro hL
  have h := (hL.2.2 _ _ _ _ _ _ _ (hs i hi) hμ hk hlive).2 rfl
  have ho : ((Z.ofInt (sa.toInt + i)).toInt - sa.toInt).toNat = i := by rw [Z.toInt_ofInt]; omega
  rw [ho, hfr] at h
  cases h

/-- **Rule 6 at the reached `memcpy`** (`g7w_memcpy.ll`): at the site of `g7w_memcpy_reached`,
* **instance**: `hM`'s lock holds at `true` (the conjunct of `g7w_memcpy_reached`), and `%p = (A, none)`
  against `.noprov` (`noprovWild`) is in `EnvRel6 true` (`hE`'s pairing clause);
* **mutation, flag at `false`**: `LockF6 … false` fails at every `μ` mapping `said` and every `m`;
* **mutation, null-block `.val` facing**: a fragment at one of `%s`'s 8 copied offsets in `said`'s
  live block refutes `LockF6 … true`, and `%p` against the null block's `.val ⟨0, A, []⟩`
  (`nullBlockWild`) is in `EnvRel` but not in `EnvRel6 true`. -/
theorem g7w_memcpy_rule6 : ∃ (F : FTab) (x : VPos) (A sa : Z) (said : N),
    Reach6 g7wP F x ∧
    (∃ md c, x.top.code = (cpI, md) :: c) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV x.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ x.st.1 m true) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf said = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ x.st.1 m) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId) k,
      μ.ι.blockOf said = some (b, sa) → m.meta? b = some k → k.live = .alive →
      ∀ i, i < 8 → ∀ q j as, m.byteAt b i = .frag q j as →
      ¬ Equiv.Whole.RelF6.LockF6 μ x.st.1 m true) ∧
    ∀ (ι : Equiv.Bridge.PtrMap) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool),
      Equiv.Whole.WildPairsF6.EnvRel6 true ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.noprov (BitVec.ofInt 64 A.toInt) res sole)] ∧
        Equiv.Sim.Instr.EnvRel ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] ∧
        ¬ Equiv.Whole.WildPairsF6.EnvRel6 true ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] := by
  obtain ⟨F, x, A, sa, said, hR, hc, hl, hls, hs, hT, hF⟩ := g7w_memcpy_reached
  refine ⟨F, x, A, sa, said, hR, hc, hl, hls, hT, hF,
    fun μ m b k hμ hk hlive i hi q j as hfr =>
      not_lockF6_true_of_frag hs μ m b k hμ hk hlive i hi q j as hfr,
    fun ι res sole => ⟨⟨Equiv.Whole.WildPairsF6.Reached.envRel_one hl (.noprovWild A res sole),
      (Equiv.Whole.WildPairsF6.Reached.wildPairs6_one_iff hl).2 ?_⟩,
      Equiv.Whole.WildPairsF6.Reached.envRel_one hl (.nullBlockWild A), fun h => ?_⟩⟩
  · simp [Equiv.Whole.WildPairsF6.WildPair]
  · have := (Equiv.Whole.WildPairsF6.Reached.wildPairs6_one_iff hl).1 h.2
    simp [Equiv.Whole.WildPairsF6.WildPair] at this

end run
end Equiv.Whole.MemIntrReachedF6
