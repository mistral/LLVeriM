import Equiv.Whole.MemIntrReachedF6
import Equiv.Whole.AllocaF6Mem
import Equiv.Whole.HeapF6

/-!
# Reached rule-6 instances of `alloca` and `malloc` at `wild := true`

`StepParts6F` fields `alloca` (`OpStepWildF6.allocaStep6W`) and `otherIntr`
(`OtherIntrWildF6.otherIntrStep6W`, `malloc`/`free`) are instantiated here for `alloca` and
`malloc`, on a reached Vellvm run with a wildcard pointer live in memory.

The program is `ao_wild.ll` (one `@main`, no globals),
`g7_roundtrip.ll`'s prefix followed by an `alloca` and a `malloc`:

```
%a = alloca i32, align 4
%s = alloca ptr, align 8
%x = ptrtoint ptr %a to i64
%p = inttoptr i64 %x to ptr
store ptr %p, ptr %s, align 8
%t = alloca ptr, align 8            ; <- x5 (alloca rule 6)
%h = call ptr @malloc(i64 8)        ; <- x6 (malloc rule 6), then x7
...                                 ; load/icmp/br, ret 7 / ret 9
```

`ao_reached` runs Vellvm's own run (`Reach6`, from `runV aoP`) to `x5`, `x6` and `x7`. `%p` is
`(A, none)` and `%s`'s 8 bytes are its `BYTE_Pointer` bytes owned by `said` at all three positions
(`WildS`). Then:

* **`ao_alloca_rule6`.** `%t` is `(nkS x5 8, some [npS x5])`, a fresh id (mapped by no `μ` with
  `ProvBound μ x5`); it pairs with every `.val q` and with no `.noprov` (mutation). `LockF6 … true`
  holds at `x6` after LLVM2Lean's `Mem.alloca` (`AllocaF6.lockF6_alloca'`); `LockF6 … false` fails at
  `x6` for every `μ` mapping `said` (mutation: the wildcard bytes persist).
* **`ao_malloc_rule6`.** The same for `%h = (nk8 x6, some [np8 x6])` (Vellvm's heap address with
  alignment 8), with `LockF6 … true` at `x7` chained from `x5` through LLVM2Lean's `Mem.alloca` and
  `Mem.malloc` (`RelF6.lockF6_malloc`), and the `LockF6 … false` mutation at `x7`.

Scope (as in `LdstReachedF6`). The Vellvm side is reached; LLVM2Lean's memory `m`, the maps
`μ`, and the `Mem.alloca`/`Mem.malloc` results are quantified, with `MemRel`/`ProvBound`/`Wf` assumed at
each source; a reached LLVM2Lean run of `ao_wild.ll` is not given. The pairing conjuncts state
`WildPair` of the Vellvm value against an arbitrary `.val`/`.noprov`, not `EnvRel6`. Not addressed:
LLVM2Lean's 16-alignment of `malloc` against Vellvm's 8 (`AddrAdmissible`), the run
past `x7` (`ret 7` is not re-run here), and `free` (no `free` in `ao_wild.ll`; `free`'s rule-6 instance and
mutation are `OtherIntrWildF6.badFree_wild`/`not_badFree_wild0` on `free_noprov.ll`'s head, not reached). Standard axioms only.
-/

namespace Equiv.Whole.AllocOtherReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I

def aoP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-alloc-other/ao_wild.v.ast"
def aoV : VProg := vellvm_prog% "fixtures/f6-alloc-other/ao_wild.v.ast"
def aoM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-alloc-other/ao_wild.ll"
theorem inF6_ao : Equiv.Fragment.InF6 aoP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_ao : lower aoP = aoV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs aoP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs aoP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs aoP = C at h0 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h2
  simp [h0, h2, aoP, aoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ao : CorrP aoP aoM :=
  ⟨lower_ao ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

section run
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 alloca_al alloca_step)
open Equiv.Whole.F6Mutations (pId sId vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step
  mallocI8 malloc8St malloc8_step logAfter_malloc8 nk8 np8 bytes8)
open Equiv.Whole.F6PtrMixRun (locE nkS npS szT allocSt storePSt alloca_reach storeP_reach
  read_allocSt_in read_allocSt_out read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.LdstReachedF6 (aId aidBound_allocSt baseBytes_len_8)
open Equiv.Whole.MemIntrReachedF6 (reach6_main0_entry_ab6)
open Equiv.Whole.F6CoverageCexRun (i64)

abbrev tId : raw_id := Name (string% "t")
abbrev hId : raw_id := Name (string% "h")

def aoDf : definition dtyp (cfg dtyp) := aoV.m_definitions[0]!
def aoB0 : block dtyp := (blks (df_instrs aoDf))[0]!

set_option maxRecDepth 10000 in
theorem ao_facts : aoV.m_definitions = [aoDf] ∧
    RM.find (init (df_instrs aoDf)) (ocfg_map (blks (df_instrs aoDf))) = some aoB0 ∧
    df_args aoDf = [] ∧
    ∃ m1 m2 m3 m4 m5 m6 m7 c, aoB0.blk_code =
      ((IId aId, INSTR_Alloca i32 [al4]), m1) ::
      ((IId sId, INSTR_Alloca ptrT [al8]), m2) ::
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4) ::
      ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5) ::
      ((IId tId, INSTR_Alloca ptrT [al8]), m6) ::
      mallocI8 hId m7 :: c ∧ metadata_range m7 = none := by
  refine ⟨by unfold aoDf aoV; rfl, rfl, by unfold aoDf aoV; rfl, _, _, _, _, _, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

/-- `%s`'s 8 bytes are the wildcard pointer `(A, none)`'s bytes, owned by `said`. -/
def WildS (σ : Equiv.Bridge.VState) (A sa : Z) (said : N) : Prop :=
  ∀ i : Nat, i < 8 → read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (sa.toInt + i)) =
    some (BYTE_Pointer (A, none) (N.ofNat i), some said)

/-- The `i64 8` argument of `malloc(i64 8)`. -/
abbrev x8 : Vellvm.Numeric.Integers.bit_int 64 := Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))

/-- A byte present below the next key stays after an `alloca`. -/
theorem wildS_allocSt {st : FusedS} {A sa : Z} {said : N} (h : WildS st.1 A sa said) (id : raw_id) (t : dtyp) (al : N) :
    WildS (allocSt st id t al).1 A sa said := by
  intro i hi
  have hz := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) al (Z.ofInt (sa.toInt + i))
    (by have := h i hi; simp only [read_byte_raw_mem] at this; rw [this]; simp)
  rw [read_allocSt_out st id t al _ hz]; exact h i hi

/-- A byte present below the next key stays after `malloc(8)`. -/
theorem wildS_malloc8 {st : FusedS} {A sa : Z} {said : N} (h : WildS st.1 A sa said) (x : raw_id) :
    WildS (malloc8St st x).1 A sa said := by
  intro i hi
  have hz : (Z.ofInt (sa.toInt + i)).toInt < (nk8 st).toInt :=
    Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) 8 (Z.ofInt (sa.toInt + i))
      (by have := h i hi; simp only [read_byte_raw_mem] at this; rw [this]; simp)
  have e : read_byte_raw_mem (Equiv.Ops.memV (malloc8St st x).1) (Z.ofInt (sa.toInt + i)) =
      read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (sa.toInt + i)) :=
    Equiv.Bridge.read_allocHeap_out { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8 _
      (fun j _ he => by
        have := congrArg Z.toInt he
        simp only [Z.toInt_ofInt] at this hz
        omega)
  rw [e]; exact h i hi

/-- **A `%x = call ptr @malloc(i64 8)` at the head of a `Reach6` position runs** (a
`LibCallStep.intr`) to `malloc8St`. -/
theorem malloc8_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (id : raw_id) (m : List (metadata dtyp)) (c : code dtyp) (hm : metadata_range m = none)
    (hxc : x.top.code = mallocI8 id m :: c) :
    ∃ log', Reach6 p F ⟨{ x.top with code := c }, x.callers, malloc8St x.st id, log'⟩ := by
  have r : RunsTo F _ x.st () (malloc8St x.st id) := malloc8_step F id m hm x.top.va x.st
  exact ⟨_, Reach6.steps hR (.step ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ c x.callers x.st _ x.log _
    (string% "malloc") hxc rfl r
    (logAfter_malloc8 F id m x.st _ x.log (nk8 x.st) (np8 x.st) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
    GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩ (.refl _))⟩

/-- **`ao_wild.ll`'s run, reached** (Vellvm's own run, `Reach6` from `runV aoP`): through the two
`alloca`s, the `ptrtoint`, the `inttoptr` and the `store` (as `LdstReachedF6.g7_store_reached`) to
`x5` (head `%t = alloca ptr, align 8`), one step to `x6` (head `%h = call ptr @malloc(i64 8)`), one step
to `x7`. `%p = (A, none)` is stored in `%s = (sa, some [said])` and the 8 wildcard bytes stay at `x5`,
`x6` and `x7`. `%t` is `(nkS x5 8, some [npS x5])` and `%h` is `(nk8 x6, some [np8 x6])`: both
fresh-aid-tagged. At `x5`, `LockF6 … true` holds for every `μ` mapping `said` to `(b, sa)` whose other
mapped ids own no pointer byte and every well-formed `m` whose block `b` has `A`'s bits. -/
theorem ao_reached : ∃ (F : FTab) (x5 x6 x7 : VPos) (A sa : Z) (said : N),
    Reach6 aoP F x5 ∧ Reach6 aoP F x6 ∧ Reach6 aoP F x7 ∧
    (∃ md c, x5.top.code = ((IId tId, INSTR_Alloca ptrT [al8]), md) :: c) ∧
    (∃ md c, x6.top.code = mallocI8 hId md :: c) ∧
    x6.st = allocSt x5.st tId ptrT 8 ∧ x7.st = malloc8St x6.st hId ∧
    Maps.lookup pId (locals x5.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    Maps.lookup sId (locals x5.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))) ∧
    Maps.lookup tId (locals x6.st) = some (DVALUE_Base (DVALUE_Pointer (nkS x5.st 8, some [npS x5.st]))) ∧
    Maps.lookup hId (locals x7.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x6.st, some [np8 x6.st]))) ∧
    WildS x5.st.1 A sa said ∧ WildS x6.st.1 A sa said ∧ WildS x7.st.1 A sa said ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV x5.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ x5.st.1 m true) := by
  obtain ⟨hdf, hfind, hargs, m1, m2, m3, m4, m5, m6, m7, c, hcode, hm7⟩ := ao_facts
  obtain ⟨F, x, hR, hx, hAB⟩ := reach6_main0_entry_ab6 aoP aoM aoDf aoB0 inF6_ao corrP_ao
    (by rw [lower_ao, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold aoDf aoV; rfl) hargs hfind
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
  have hR3 : Reach6 aoP F ⟨{ x.top with code := _ }, x.callers, s3, l2⟩ :=
    Reach6.steps hR2 (.step (vstep6_instr (q := lower aoP) _ _ _ x.callers st2 s3 l2 l2 rfl rfl r3 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%p = inttoptr i64 %x to ptr`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let s4 := withLocals s3 (Maps.add pId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals s3))
  have hR4 : Reach6 aoP F ⟨{ x.top with code := _ }, x.callers, s4, l2⟩ :=
    Reach6.steps hR3 (.step (vstep6_instr (q := lower aoP) _ _ _ x.callers s3 s4 l2 l2 rfl rfl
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
  have hs5 : WildS st5.1 A (nkS st1 8) (npS st1) := by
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
        have hk : (nkS st1 8).toInt = (Vellvm.Semantics.Handlers.next_key_with_alignment
            st1.fst.state_memory_stack.Memory_stack_memory 8).toInt := rfl
        have hsz : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := s8
        omega
      · have h1 := hAB1 z _ _ h
        have h2 := Equiv.Ops.next_provenance_toNat_gt st1.1.state_provenance
        exact absurd h1 (by simp only [npS] at h2 ⊢; omega)
  have hA : Equiv.Bridge.InRange64 (A, none) := Equiv.Bridge.Int.unsigned_range 64 i
  -- `%t = alloca ptr, align 8`
  obtain ⟨l6, hR6⟩ := alloca_reach hR5 tId ptrT [al8] 8 m6 _ rfl rfl rfl rfl
  generalize hst6 : allocSt st5 tId ptrT 8 = st6 at hR6
  -- `%h = call ptr @malloc(i64 8)`
  obtain ⟨l7, hR7⟩ := malloc8_reach hR6 hId m7 c hm7 rfl
  have hs6 : WildS st6.1 A (nkS st1 8) (npS st1) := hst6 ▸ wildS_allocSt hs5 tId ptrT 8
  refine ⟨F, _, _, _, A, nkS st1 8, npS st1, hR5, hR6, hR7, ⟨m6, _, rfl⟩, ⟨m7, c, rfl⟩, hst6.symm, rfl,
    hl5 ▸ hlp, hl5 ▸ hls, ?_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, hs5, hs6, wildS_malloc8 hs6 hId, ?_⟩
  · rw [← hst6]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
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

/-- A fresh allocation id (`next_provenance`) is mapped by no `μ` under `ProvBound`. -/
theorem fresh_unmapped {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} (h : Equiv.Ops.ProvBound μ σ) :
    μ.ι.blockOf (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) = none := by
  cases he : μ.ι.blockOf _ with
  | none => rfl
  | some e =>
    have h1 := h.1 _ e he
    have h2 := Equiv.Ops.next_provenance_toNat_gt σ.state_provenance
    omega

/-- **Rule 6 at a reached `alloca`** (`StepParts6F.alloca`, `OpStepWildF6.allocaStep6W`), on
`ao_wild.ll`'s `%t = alloca ptr, align 8` at `x5`, the step to `x6`, with the wildcard `%p` stored in
`%s`:
* `%t` is fresh and aid-tagged: `(nkS x5 8, some [npS x5])`, and `npS x5` is mapped by no `μ` with
  `ProvBound μ x5` (fresh on Vellvm's side);
* `%t` pairs with every LLVM2Lean `.val q` (`WildPair`), and **mutation**: with no `.noprov`;
* `LockF6 … true` holds at `x6` for every `μ'` extending `μ` by at most the new id and every `m'` that
  LLVM2Lean's `Mem.alloca` returns from an `m` as in `ao_reached`'s `x5` clause (with `MemRel`,
  `ProvBound` at `x5`) (`AllocaF6.lockF6_alloca'`);
* **mutation**: `LockF6 … false` fails at `x6` for every `μ` mapping `said` (the wildcard bytes of
  `%s` persist across the `alloca`).
LLVM2Lean's `μ`/`m`/`q` are quantified, as in `LdstReachedF6`. -/
theorem ao_alloca_rule6 : ∃ (F : FTab) (x5 x6 : VPos) (A sa : Z) (said : N),
    Reach6 aoP F x5 ∧ Reach6 aoP F x6 ∧
    (∃ md c, x5.top.code = ((IId tId, INSTR_Alloca ptrT [al8]), md) :: c) ∧
    x6.st = allocSt x5.st tId ptrT 8 ∧
    Maps.lookup tId (locals x6.st) = some (DVALUE_Base (DVALUE_Pointer (nkS x5.st 8, some [npS x5.st]))) ∧
    (∀ μ : Equiv.Bridge.MemMap, Equiv.Ops.ProvBound μ x5.st.1 → μ.ι.blockOf (npS x5.st) = none) ∧
    (∀ q : LLVM2Lean.IR.Ptr, WildPairsF6.WildPair (nkS x5.st 8, some [npS x5.st]) (.val q)) ∧
    (∀ x res sole st, ¬ WildPairsF6.WildPair (nkS x5.st 8, some [npS x5.st]) (.noprov x res sole st)) ∧
    (∀ (μ μ' : Equiv.Bridge.MemMap) (m m' : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
      (size al c : Nat) (d : Bool) (q : LLVM2Lean.IR.Ptr),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV x5.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i = .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Bridge.MemRel μ x5.st.1 m → Equiv.Ops.ProvBound μ x5.st.1 →
      (∀ aid e, μ'.ι.blockOf aid = some e → μ.ι.blockOf aid = some e ∨ aid = npS x5.st) →
      m.alloca size al d c = .ok (q, m') →
      Equiv.Whole.RelF6.LockF6 μ' x6.st.1 m' true) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf said = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ x6.st.1 m) := by
  obtain ⟨F, x5, x6, x7, A, sa, said, hR5, hR6, -, hc5, -, h56, -, -, -, ht, -, -, hs6, -, hL5⟩ := ao_reached
  refine ⟨F, x5, x6, A, sa, said, hR5, hR6, hc5, h56, ht, fun μ h => fresh_unmapped h,
    fun q => WildPairsF6.wildPair_alloc _ _ q, fun x res sole st => by simp [WildPairsF6.WildPair], ?_, ?_⟩
  · intro μ μ' m m' b size al c d q hμ hoth hw hm hmem hprov hle hL
    have hv : dtyp_eqb ptrT (DTYPE_Base DTYPE_Void) = false := by decide
    obtain ⟨va, hr⟩ : ∃ va, Equiv.Ops.runMemE (handle_memoryM (Alloca ptrT 1 (some 8))) x5.st.1 =
        .raise_ret (x6.st.1, va) := ⟨_, by rw [h56]; exact Equiv.Ops.AllocaAux.alloca_run ptrT 1 (some 8) x5.st.1 hv⟩
    exact Equiv.Whole.AllocaF6.lockF6_alloca' (hL5 μ m b hμ hoth hw hm) hmem hprov hw hle ptrT 1 (some 8)
      hv hr hL
  · intro μ m e he hL
    exact (hL.1 _ (A, none) _ _ e (by simpa using hs6 0 (by decide)) he).2 rfl

/-- **Rule 6 at a reached `malloc`** (`StepParts6F.otherIntr`, `OtherIntrWildF6.otherIntrStep6W`), on
`ao_wild.ll`'s `%h = call ptr @malloc(i64 8)` at `x6`, the step to `x7`, with the wildcard `%p` stored in
`%s`:
* `%h` is fresh and aid-tagged: `(nk8 x6, some [np8 x6])`, and `np8 x6` is mapped by no `μ` with
  `ProvBound μ x6`;
* `%h` pairs with every LLVM2Lean `.val q` (`WildPair`), and **mutation**: with no `.noprov`;
* `LockF6 … true` holds at `x7`, chained from `x5`: for `μ`/`m` as in `ao_reached`'s `x5` clause, an
  LLVM2Lean `Mem.alloca` (`m → m6`, `μ → μ6`, `AllocaF6.lockF6_alloca'`) and then an LLVM2Lean
  `Mem.malloc` (`m6 → m'`, `μ6 → μ'`, each map extended by at most the new id, `RelF6.lockF6_malloc`),
  with `MemRel`/`ProvBound`/`Wf` assumed at each source;
* **mutation**: `LockF6 … false` fails at `x7` for every `μ` mapping `said` (the wildcard bytes of
  `%s` persist across the `malloc`).
LLVM2Lean's `μ`/`m`/`q` are quantified, as in `LdstReachedF6`. -/
theorem ao_malloc_rule6 : ∃ (F : FTab) (x5 x6 x7 : VPos) (A sa : Z) (said : N),
    Reach6 aoP F x6 ∧ Reach6 aoP F x7 ∧
    (∃ md c, x6.top.code = mallocI8 hId md :: c) ∧
    x7.st = malloc8St x6.st hId ∧
    Maps.lookup hId (locals x7.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x6.st, some [np8 x6.st]))) ∧
    (∀ μ : Equiv.Bridge.MemMap, Equiv.Ops.ProvBound μ x6.st.1 → μ.ι.blockOf (np8 x6.st) = none) ∧
    (∀ q : LLVM2Lean.IR.Ptr, WildPairsF6.WildPair (nk8 x6.st, some [np8 x6.st]) (.val q)) ∧
    (∀ x res sole st, ¬ WildPairsF6.WildPair (nk8 x6.st, some [np8 x6.st]) (.noprov x res sole st)) ∧
    x6.st = allocSt x5.st tId ptrT 8 ∧
    (∀ (μ μ6 μ' : Equiv.Bridge.MemMap) (m m6 m' : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
      (asize aal ac : Nat) (ad : Bool) (qa : LLVM2Lean.IR.Ptr) (fam : LLVM2Lean.IR.Fam)
      (size align c : Nat) (sc : Bool) (q : LLVM2Lean.IR.Ptr),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV x5.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i = .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Bridge.MemRel μ x5.st.1 m → Equiv.Ops.ProvBound μ x5.st.1 →
      (∀ aid e, μ6.ι.blockOf aid = some e → μ.ι.blockOf aid = some e ∨ aid = npS x5.st) →
      m.alloca asize aal ad ac = .ok (qa, m6) →
      Equiv.Bridge.MemRel μ6 x6.st.1 m6 → Equiv.Ops.ProvBound μ6 x6.st.1 → m6.Wf →
      (∀ aid e, μ'.ι.blockOf aid = some e → μ6.ι.blockOf aid = some e ∨ aid = np8 x6.st) →
      m6.malloc fam size align sc c = .ok (q, m') →
      Equiv.Whole.RelF6.LockF6 μ' x7.st.1 m' true) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf said = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ x7.st.1 m) := by
  obtain ⟨F, x5, x6, x7, A, sa, said, -, hR6, hR7, -, hc6, h56, h67, -, -, -, hh, -, -, hs7, hL5⟩ := ao_reached
  refine ⟨F, x5, x6, x7, A, sa, said, hR6, hR7, hc6, h67, hh, fun μ h => fresh_unmapped h,
    fun q => WildPairsF6.wildPair_alloc _ _ q, fun x res sole st => by simp [WildPairsF6.WildPair], h56, ?_, ?_⟩
  · intro μ μ6 μ' m m6 m' b asize aal ac ad qa fam size align c sc q hμ hoth hw0 hm hmem0 hprov0 hle0 hLa
      hmem hprov hw hle hL
    have hv : dtyp_eqb ptrT (DTYPE_Base DTYPE_Void) = false := by decide
    obtain ⟨va, hra⟩ : ∃ va, Equiv.Ops.runMemE (handle_memoryM (Alloca ptrT 1 (some 8))) x5.st.1 =
        .raise_ret (x6.st.1, va) := ⟨_, by rw [h56]; exact Equiv.Ops.AllocaAux.alloca_run ptrT 1 (some 8) x5.st.1 hv⟩
    have hL6 := Equiv.Whole.AllocaF6.lockF6_alloca' (hL5 μ m b hμ hoth hw0 hm) hmem0 hprov0 hw0 hle0 ptrT 1
      (some 8) hv hra hLa
    obtain ⟨v, hr⟩ : ∃ v, Equiv.Ops.runMemE (handle_malloc
        [.DVALUE_I 64 x8] 8) x6.st.1 = .raise_ret (x7.st.1, v) :=
      ⟨_, by rw [h67, Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; rfl⟩
    exact Equiv.Whole.RelF6.lockF6_malloc hL6 hmem hprov hw hle 64 x8 8 hr hL
  · intro μ m e he hL
    exact (hL.1 _ (A, none) _ _ e (by simpa using hs7 0 (by decide)) he).2 rfl

end run
end Equiv.Whole.AllocOtherReachedF6
