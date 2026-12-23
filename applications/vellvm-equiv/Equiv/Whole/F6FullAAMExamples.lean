import Equiv.Whole.F6FullAAM
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.F6PtrMixArm2Run

/-!
# Rule 6 for `NoRelocObsM`

- `noRelocObsM_alloca8_mis16` and `not_noRelocObs_alloca8_mis16` (instance, strictly wider):
  `alloca8_mis16` is `%a = alloca [8 x i8],
  align 16; %b = alloca i64, align 8; store i64 7, ptr %b; ptrtoint ptr %b`. It has no call, so no
  reached head is a `malloc` (`MallocMade` is empty) and `NoRelocObsM` holds. On Vellvm's run `%b`
  is logged with alignment 8 at `%a`'s base + 8, which is `8 mod 16` (`nk_after_arr`), so `%b` is a
  `RelocAid` and its `ptrtoint` is the sink: `NoRelocObs` fails. `alloca8_mis16_wider` is
  conditional: given `RunHypF6X (AddrAdmissibleAA a8P) a8P` (the first conjunct, the same in both
  hypotheses, which this file does not prove), the program satisfies `RunHypF6AAM` and not
  `RunHypF6AA`. The second half (`¬ RunHypF6AA`) is unconditional.
- `heap_gap_reach_mallocObs` and `not_noRelocObsM_heap_gap` (mutation): on `heap_gap.ll` the
  relocated `malloc(8)` block's id is the next id at a reached `malloc` head, so it is a `MallocAid`
  and its `ptrtoint` is still the sink at the Head arm.
- `noRelocObsM_of_noMalloc`: a program none of whose reached heads is a `malloc` has `NoRelocObsM`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.F6FullAAMExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAM
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## No reached `malloc` -/

/-- No sink over an empty set. -/
theorem not_badAddrObs_empty {S : N → Prop} (hS : ∀ aid, ¬ S aid) {F : FTab} {x : VPos} :
    ¬ BadAddrObs S F x := by
  intro h
  rcases h with ⟨o, v, c, aid, h1, h2, h3, h4⟩ |
    ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c, aid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ |
    ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, sp, k, aid', pp, idx, c, aid, h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨t, e, a, aid, h1, h2, h3, h4, h5⟩
  · exact hS _ h4.1
  · exact hS _ h10
  · exact hS _ h8
  · exact hS _ h5

/-- **No reached `malloc` head gives `NoRelocObsM`**: `MallocMade` is empty, so is `MallocAid`. -/
theorem noRelocObsM_of_noMalloc {p : Equiv.Fragment.Prog}
    (h : ∀ F y, Reach6 p F y → GlueF4.headMalloc y = none) : NoRelocObsM p :=
  fun F x _ hB => not_badAddrObs_empty (fun aid ⟨_, y, hy, hm, _⟩ => by
    rw [h F y hy] at hm; cases hm) hB

/-- A non-call head is not a `malloc` head. -/
theorem headMalloc_of_code {x : VPos} {l : code dtyp} (hc : x.top.code = l)
    (hl : ∀ i ∈ l, isCall i = false) : GlueF4.headMalloc x = none := by
  cases l with
  | nil => simp only [GlueF4.headMalloc, hc]
  | cons i c =>
    have hi := hl i List.mem_cons_self
    obtain ⟨⟨iid, ins⟩, md⟩ := i
    simp only [GlueF4.headMalloc, hc]
    cases ins <;> simp_all [isCall]

/-! ## `alloca8_mis16.ll` -/

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Array

def a8P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-reloc-suite/alloca8_mis16.v.ast"
def a8V : VProg := vellvm_prog% "fixtures/d0039-reloc-suite/alloca8_mis16.v.ast"
def a8M : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-reloc-suite/alloca8_mis16.ll"
theorem inF6_a8 : Equiv.Fragment.InF6 a8P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_a8 : lower a8P = a8V := by
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs a8P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs a8P = C at h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h1
  simp [h1, a8P, a8V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_a8 : CorrP a8P a8M :=
  ⟨lower_a8 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

section run
open Equiv.Whole.RunHypF3Reach (al8)
open Equiv.Whole.RunHypF3Flags23 (al16)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE allocSt nkS npS szT read_allocSt_in)
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)

def a8Df : definition dtyp (cfg dtyp) := a8V.m_definitions[0]!
def a8B0 : block dtyp := (blks (df_instrs a8Df))[0]!

abbrev arr8 : dtyp := DTYPE_Array false 8 (DTYPE_Base (DTYPE_I 8))
abbrev iId : raw_id := Name (string% "i")
abbrev c7 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))

set_option maxRecDepth 10000 in
theorem a8_facts : a8V.m_definitions = [a8Df] ∧ a8V.m_globals = [] ∧
    RM.find (init (df_instrs a8Df)) (ocfg_map (blks (df_instrs a8Df))) = some a8B0 ∧
    df_args a8Df = [] ∧
    (∃ iid t op md, a8B0.blk_term = ((iid, TERM_Ret (t, op)), md)) ∧
    (∀ i ∈ a8B0.blk_code, isCall i = false) ∧
    ∃ m1 m2 m3 m4 c, a8B0.blk_code =
      ((IId aId, INSTR_Alloca arr8 [al16]), m1) ::
      ((IId bId, INSTR_Alloca i64 [al8]), m2) ::
      ((IVoid 0, INSTR_Store (i64, c7) (ptrT, locE bId) [al8]), m3) ::
      p2i iId bId m4 :: c :=
  ⟨by unfold a8Df a8V; rfl, rfl, rfl, by unfold a8Df a8V; rfl, ⟨_, _, _, _, rfl⟩, by decide +kernel,
    _, _, _, _, _, rfl⟩

set_option maxRecDepth 100000 in
theorem modF4_a8 : Equiv.Ops.MemInvInitF4.ModF4 (lower a8P) a8M where
  globals := by rw [lower_a8]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_a8]; decide +kernel
  nodup := by rw [lower_a8]; decide +kernel
  noKernel := by decide +kernel

/-! ### `NoRelocObsM`: no reached head is a `malloc` -/

/-- `alloca8_mis16.ll`'s layout: one call-free block. -/
def a8Layout : RunHypTplF6.Layout a8P where
  df := a8Df
  b0 := a8B0
  bs := [a8B0]
  defs := by rw [lower_a8]; exact a8_facts.1
  find0 := a8_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact .inl (a8_facts.2.2.2.2.2.1 i hi)

def a8I (_ : block dtyp) (_ : Nat) (_ : VPos) : Prop := True

theorem a8_jump : RunHypTplF6.TplJump a8Layout a8I := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [a8B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := a8_facts.2.2.2.2.1
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `alloca8_mis16.ll` is a suffix of its one call-free block.** -/
theorem reach_a8_tpl : ∀ F x, Reach6 a8P F x → RunHypTplF6.TInv a8Layout a8I x :=
  RunHypTplF6.reach6_tpl a8Layout a8I (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (RunHypTplF6.tplLib_of_callFree a8Layout (fun b hb i hi => by
      have hb : b ∈ [a8B0] := hb
      rw [List.mem_singleton] at hb; subst hb; exact a8_facts.2.2.2.2.2.1 i hi) a8I) a8_jump

/-- No reached head of `alloca8_mis16.ll` is a `malloc`. -/
theorem headMalloc_a8 (F : FTab) (y : VPos) (hR : Reach6 a8P F y) : GlueF4.headMalloc y = none := by
  obtain ⟨-, -, b, hb, k, -, hcode, -⟩ := reach_a8_tpl F y hR
  have hb : b ∈ [a8B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  exact headMalloc_of_code hcode (fun i hi => a8_facts.2.2.2.2.2.1 i (List.mem_of_mem_drop hi))

/-- **Instance**: `NoRelocObsM` holds on `alloca8_mis16.ll`. -/
theorem noRelocObsM_alloca8_mis16 : NoRelocObsM a8P :=
  noRelocObsM_of_noMalloc headMalloc_a8

/-! ### `¬ NoRelocObs`: `%b` is a `RelocAid` and its `ptrtoint` is reached -/

/-- **An `alloca` with its log entry**: `F6PtrMixRun.alloca_reach` with the log written out. -/
theorem alloca_reachL {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (al : N) (m : List (metadata dtyp))
    (c : code dtyp) (hxc : x.top.code = ((IId id, INSTR_Alloca t anns), m) :: c)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hea : Vellvm.Semantics.Attributes.explicit_alignment anns = some al) :
    Reach6 p F ⟨{ x.top with code := c }, x.callers, allocSt x.st id t al,
      fun a => if a = npS x.st then some ⟨nkS x.st al,
        1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t anns⟩ else x.log a⟩ := by
  have hAl := Equiv.Whole.RunHypF3Reach.alloca_al t al x.st.1 hv
  rw [← hea] at hAl
  have hr : RunsTo F (denote_instr ((IId id, INSTR_Alloca t anns), m) x.top.va) x.st () (allocSt x.st id t al) :=
    Equiv.Whole.RunHypF3Reach.alloca_step F id t anns m x.top.va hne x.st _ _ hAl
  have hlp : Maps.lookup id (locals (allocSt x.st id t al)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hcnt : AllocaCount F anns x.st 1 := by unfold AllocaCount; rw [hne]
  exact Reach6.steps hR (.step (vstep6_instr (q := lower p) x.top _ c x.callers x.st _ x.log _
    hxc rfl hr ⟨1, _, _, _, hcnt, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl) (.refl _))

/-- **After `alloca [8 x i8], align 16`, the next 8-aligned key is its base + 8**, so `8 mod 16`. -/
theorem nk_after_arr (st : FusedS) :
    (nkS (allocSt st aId arr8 16) 8).toInt = (nkS st 16).toInt + 8 := by
  have hd : (16:Int) ∣ (nkS st 16).toInt := Equiv.Whole.RunHypF3Flags23.nk_dvd16 _
  have hpos : 0 < (nkS st 16).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have s8 : szT arr8 = 8 := by decide +kernel
  obtain ⟨mb, htop⟩ := read_allocSt_in st aId arr8 16 7 (by rw [s8]; omega)
  have hn : (8 : N).toNat = 8 := rfl
  show (next_key_with_alignment _ 8).toInt = _
  rw [nextKey_of_top _ 8 (Z.ofInt ((nkS st 16).toInt + (7 : Nat)))]
  · rw [Z.toInt_ofInt, hn]; unfold LLVM2Lean.IR.alignTo; simp only [if_neg (by decide : (8:Nat) ≠ 0)]; omega
  · show read_byte_raw_mem _ _ ≠ none; rw [htop]; simp
  · rw [Z.toInt_ofInt]; omega
  · intro k hk
    rw [Z.toInt_ofInt]
    by_cases hin : k.toInt < (nkS st 16).toInt + 8
    · omega
    · exfalso
      have hk' : read_byte_raw_mem (Equiv.Ops.memV (allocSt st aId arr8 16).1) k ≠ none := hk
      have hout : read_byte_raw_mem (Equiv.Ops.memV (allocSt st aId arr8 16).1) k =
          read_byte_raw_mem (Equiv.Ops.memV st.1) k := by
        show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _
        rw [Equiv.Ops.MainEntryF4.read_alloc, dif_neg]
        rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]
        intro ⟨h1, h2⟩
        have e : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arr8).toNat : Int) = 8 := by
          rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arr8).toNat = szT arr8 from rfl, s8]; rfl
        have e2 : (next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory 16).toInt =
          (nkS st 16).toInt := rfl
        omega
      rw [hout] at hk'
      have : k.toInt < (nkS st 16).toInt := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) 16 k hk'
      omega

/-- **Mutation of `NoRelocObs` on `alloca8_mis16.ll`**: Vellvm logs `%b` with alignment 8 at a base
`8 mod 16`, and `ptrtoint ptr %b` is reached: the sink at `RelocAid`. -/
theorem alloca8_mis16_reach_relocObs : ∃ F x, Reach6 a8P F x ∧ BadAddrObsAA (RelocAid x) F x := by
  obtain ⟨hdf, hgl, hfind, hargs, -, -, m1, m2, m3, m4, c, hcode⟩ := a8_facts
  obtain ⟨F, x, hR, hx, -, -, -, -⟩ := reach6_main0_entry a8P a8M a8Df a8B0
    modF4_a8 (by rw [lower_a8]; decide +kernel) (by rw [lower_a8]; decide +kernel)
    (by rw [lower_a8, hgl]; decide) (by rw [lower_a8, hgl]; decide)
    (by rw [lower_a8, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold a8Df a8V; rfl) hargs hfind
  rw [hcode] at hx
  have s8 : szT i64 = 8 := by decide +kernel
  have hR1 := alloca_reachL hR aId arr8 [al16] 16 m1 _ hx rfl rfl rfl
  have hR2 := alloca_reachL hR1 bId i64 [al8] 8 m2 _ rfl rfl rfl rfl
  generalize hst1 : allocSt x.st aId arr8 16 = st1 at hR1 hR2
  have hnk : (nkS st1 8).toInt % 16 = 8 := by
    have hd : (16:Int) ∣ (nkS x.st 16).toInt := Equiv.Whole.RunHypF3Flags23.nk_dvd16 _
    rw [← hst1, nk_after_arr]; omega
  generalize hst2 : allocSt st1 bId i64 8 = st2 at hR2
  have hlb : Maps.lookup bId (locals st2) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    rw [← hst2]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hown : ∀ i : Nat, i < szT i64 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st2.1)
      (Z.ofInt ((nkS st1 8).toInt + i)) = some (mb, some (npS st1)) := by
    intro i hi; rw [← hst2]; exact read_allocSt_in st1 bId i64 8 i hi
  obtain ⟨i7, hv7⟩ : ∃ i, atomVal (locals st2) (some i64) c7 = some (DVALUE_Base (DVALUE_I 64 i)) :=
    ⟨_, by with_unfolding_all rfl⟩
  have hR3 := Equiv.Whole.F6PtrMixArm2Run.storeB_reach hR2 0 (DTYPE_I 64) c7 bId m3 _ rfl
    (DVALUE_I 64 i7) _ _ hv7 hlb (Equiv.Whole.RunHypF3frExamples.nk_dvd8 _) hown
  refine ⟨F, _, hR3, F6FullAAExamples.p2i_relocObs F _ iId bId m4 c rfl _ _ hlb
    ⟨⟨nkS st1 8, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64, declAlign i64 [al8]⟩,
      ?_, rfl, hnk⟩⟩
  show (if npS st1 = npS st1 then _ else _) = _
  rw [if_pos rfl]

/-- **`NoRelocObs` fails on `alloca8_mis16.ll`.** -/
theorem not_noRelocObs_alloca8_mis16 : ¬ NoRelocObs a8P := fun h =>
  let ⟨F, x, hR, hB⟩ := alloca8_mis16_reach_relocObs
  h F x hR hB

/-- **The variant is strictly wider on `alloca8_mis16.ll`, conditionally**: *given* the first
conjunct `RunHypF6X (AddrAdmissibleAA a8P) a8P` (the same in both hypotheses; a premise here, not
proved in this file), the program satisfies `RunHypF6AAM` and not `RunHypF6AA`. The second
conclusion does not use the premise (`not_noRelocObs_alloca8_mis16`). -/
theorem alloca8_mis16_wider (h : RunHypF6X (AddrAdmissibleAA a8P) a8P) :
    RunHypF6AAM a8P ∧ ¬ RunHypF6AA a8P :=
  ⟨⟨h, noRelocObsM_alloca8_mis16⟩, fun h' => not_noRelocObs_alloca8_mis16 h'.2⟩

end run

/-! ## Mutation: `heap_gap.ll` -/

set_option maxRecDepth 100000 in
/-- **Mutation** of `NoRelocObsM`: on Vellvm's run of `heap_gap.ll`, the relocated `malloc(8)` block
(`F6FullAAExamples.heap_gap_reach_relocObs`) has the next id at a reached `malloc` head, so it is a
`MallocAid`, and its `ptrtoint` is reached: the sink at the Head arm. -/
theorem heap_gap_reach_mallocObs : ∃ F x, Reach6 heap_gapP F x ∧ BadAddrObsAA (MallocAid heap_gapP F x) F x := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR1 : Reach6 heap_gapP F x1 := Reach6.steps hR (.step st1 (.refl _))
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR2 : Reach6 heap_gapP F x2 := Reach6.steps hR1 (.step st2 (.refl _))
  -- both `malloc` ids are made at reached `malloc` heads
  have hM0 : MallocMade heap_gapP F (np8 x.st) :=
    ⟨x, hR, by simp only [GlueF4.headMalloc, hxc]; rw [if_pos (by decide +kernel)]; rfl, rfl⟩
  have hM1 : MallocMade heap_gapP F (np8 (malloc8St x.st pId)) :=
    ⟨x1, hR1, by
      show (GlueF4.headMalloc ⟨{ x.top with code := mallocI8 qId m2 :: _ }, _, _, _⟩).isSome = true
      simp only [GlueF4.headMalloc]; rw [if_pos (by decide +kernel)]; rfl, rfl⟩
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    refine ⟨F, _, Reach6.steps hR2 (.step st3 (.refl _)), p2i_addrObs F _ bId qId m4 c rfl
      (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId)) ?_
      ⟨F6FullAAExamples.relocAid_mLog _ _ (nk8 (malloc8St x.st pId)) ?_ ?_ ?_, hM1⟩⟩
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · rw [nk8_after]; omega
    · rw [nk8_after]; omega
  · refine ⟨F, x2, hR2, p2i_addrObs F x2 aId pId m3 _ rfl _ _ hp2
      ⟨F6FullAAExamples.relocAid_mLog _ _ (nk8 x.st) ?_ hd h16, hM0⟩⟩
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]

/-- **`NoRelocObsM` fails on `heap_gap.ll`.** -/
theorem not_noRelocObsM_heap_gap : ¬ NoRelocObsM heap_gapP := fun h =>
  let ⟨F, x, hR, hB⟩ := heap_gap_reach_mallocObs
  h F x hR hB

end Equiv.Whole.F6FullAAMExamples
