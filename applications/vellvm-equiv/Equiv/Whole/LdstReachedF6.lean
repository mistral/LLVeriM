import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.RelF6

/-!
# A reached stored `inttoptr` result: `LockF6 … true` holds, `LockF6 … false` fails

This file gives a reached instance of the store class at `wild`: a stored `inttoptr` result, with
`LockF6 … true` holding and `LockF6 … false` failing. It uses `g7_roundtrip.ll`, because it stores
the `inttoptr` result and reads it back, while `wild_inside.ll` only loads through it.

The program is `g7_roundtrip.ll` (`fixtures/f6-badwild-footprint/`, one `@main`, no
globals):

```
%a = alloca i32, align 4
%s = alloca ptr, align 8
%x = ptrtoint ptr %a to i64
%p = inttoptr i64 %x to ptr
store ptr %p, ptr %s, align 8
%q = load ptr, ptr %s, align 8      ; <- the reached position
```

`g7_store_reached` runs Vellvm's own run (`Reach6`, from `runV g7P`) through the two `alloca`s,
the `ptrtoint`, the `inttoptr` and the `store`, up to the `load`. There `%p` is `(A, none)` (a
wildcard pointer), and the 8 bytes of `%s`'s block are `BYTE_Pointer (A, none) i`, owned by `%s`'s
allocation id `said`. Then:

* **`true` holds.** For every `μ` whose only mapped allocation is `said`, at `%s`'s address, and every
  well-formed LLVM2Lean memory `m` whose `%s` block holds the address bits of `A` as `.bits` bytes
  (what LLVM2Lean's `Mem.store` writes for a provenance-free `.val`), `LockF6 μ σ m true` holds.
* **`false` fails.** For every `μ` that maps `said` (to any block) and every `m`, `LockF6 μ σ m`
  (at `wild := false`) fails: `PtrBytesOk false` asks `p.2 ≠ none` of `%s`'s byte 0.

Scope. The Vellvm state is reached. The LLVM2Lean memory `m` and the map `μ` are quantified, not
reached: the `true` conjunct is stated for every `m` whose `%s` block has the stored bits, and `μ` maps
only `said`. A reached LLVM2Lean run of `g7_roundtrip.ll` with the oracle answering Vellvm's placements
is left open. The `false` conjunct needs nothing of `m`, so it holds at every `m`.
No shared statement changes. Standard axioms only.
-/

namespace Equiv.Whole.LdstReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `fixtures/f6-badwild-footprint/g7_roundtrip.ll` -/

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I

def g7P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-badwild-footprint/g7_roundtrip.v.ast"
def g7V : VProg := vellvm_prog% "fixtures/f6-badwild-footprint/g7_roundtrip.v.ast"
def g7M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-badwild-footprint/g7_roundtrip.ll"
theorem inF6_g7 : Equiv.Fragment.InF6 g7P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g7 : lower g7P = g7V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [g7P, g7V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_g7 : CorrP g7P g7M :=
  ⟨lower_g7 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

section run
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6CoverageCexRun (i64 reach6_main0_entry_ab)
open Equiv.Whole.F6PtrMixRun (locE nkS npS szT allocSt storePSt alloca_reach storeP_reach read_allocSt_in
  read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)

abbrev aId : raw_id := Name (string% "a")

theorem baseBytes_len_8 (v : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ((Equiv.Whole.F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer v)).length : Int) = 8 := by
  rw [baseBytes_ptr_len]; rfl

set_option maxRecDepth 100000 in
theorem modF4_g7 : Equiv.Ops.MemInvInitF4.ModF4 (lower g7P) g7M where
  globals := by rw [lower_g7]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g7]; decide +kernel
  nodup := by rw [lower_g7]; decide +kernel
  noKernel := by decide +kernel

def g7Df : definition dtyp (cfg dtyp) := g7V.m_definitions[0]!
def g7B0 : block dtyp := (blks (df_instrs g7Df))[0]!

set_option maxRecDepth 10000 in
theorem g7_facts : g7V.m_definitions = [g7Df] ∧ g7V.m_globals = [] ∧
    RM.find (init (df_instrs g7Df)) (ocfg_map (blks (df_instrs g7Df))) = some g7B0 ∧
    df_args g7Df = [] ∧
    ∃ m1 m2 m3 m4 m5 m6 c, g7B0.blk_code =
      ((IId aId, INSTR_Alloca i32 [al4]), m1) ::
      ((IId sId, INSTR_Alloca ptrT [al8]), m2) ::
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4) ::
      ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5) ::
      ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m6) :: c := by
  exact ⟨by unfold g7Df g7V; rfl, rfl, rfl, by unfold g7Df g7V; rfl, _, _, _, _, _, _, _, rfl⟩

/-- `alloca` keeps `AidBound`: the new bytes carry the new id, which is the new counter. -/
theorem aidBound_allocSt (st : FusedS) (id : raw_id) (t : dtyp) (al : N)
    (h : Equiv.Ops.MainEntryF4.AidBound st.1) : Equiv.Ops.MainEntryF4.AidBound (allocSt st id t al).1 := by
  intro z mb a hz
  change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _ at hz
  rw [Equiv.Ops.MainEntryF4.read_alloc] at hz
  show a.toNat ≤ (Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance).toNat
  split at hz
  · cases hz; exact Nat.le_refl _
  · have := h z mb a hz
    have := Equiv.Ops.next_provenance_toNat_gt st.1.state_provenance
    omega

/-- **`g7_roundtrip.ll` reaches a stored `inttoptr` result**. On Vellvm's
run, at `%q = load ptr, ptr %s`: `%p` is the wildcard pointer `(A, none)`, `%s` is `(sa, some [said])`,
and `%s`'s 8 bytes are `%p`'s `BYTE_Pointer` bytes owned by `said`. `LockF6 … true` holds there for
every `μ` mapping `said` to `(b, sa)` whose other mapped ids own no `BYTE_Pointer` byte (so `%a`'s id may
be mapped too, as on a run), and every well-formed `m` whose block `b` holds `A`'s address bits; `LockF6 … false` fails for every `μ` mapping `said` and every `m`. -/
theorem g7_store_reached : ∃ (F : FTab) (x : VPos) (A sa : Z) (said : N),
    Reach6 g7P F x ∧
    (∃ md c, x.top.code = ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), md) :: c) ∧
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
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, m5, m6, c, hcode⟩ := g7_facts
  obtain ⟨F, x, hR, hx, hAB⟩ := reach6_main0_entry_ab g7P g7M g7Df g7B0
    modF4_g7 (by rw [lower_g7]; decide +kernel) (by rw [lower_g7]; decide +kernel)
    (by rw [lower_g7, hgl]; decide) (by rw [lower_g7, hgl]; decide)
    (by rw [lower_g7, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7Df g7V; rfl) hargs hfind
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
  have hR3 : Reach6 g7P F ⟨{ x.top with code := _ }, x.callers, s3, l2⟩ :=
    Reach6.steps hR2 (.step (vstep6_instr (q := lower g7P) _ _ _ x.callers st2 s3 l2 l2 rfl rfl r3 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%p = inttoptr i64 %x to ptr`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let s4 := withLocals s3 (Maps.add pId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals s3))
  have hR4 : Reach6 g7P F ⟨{ x.top with code := _ }, x.callers, s4, l2⟩ :=
    Reach6.steps hR3 (.step (vstep6_instr (q := lower g7P) _ _ _ x.callers s3 s4 l2 l2 rfl rfl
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

end run
end Equiv.Whole.LdstReachedF6
