import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.Whole.LogClosedAtF0
import Equiv.Whole.AARelocSinkF6LoadPuts
import Equiv.Whole.RelF6ReadersAALift
import Equiv.Whole.AARelocWitnessF6Adm

/-!
# The reached relocated load head at `F0`

For the F1/F2 head-local links: `ReadersAALift.LoadLinkHead R` asks,
at a reached load head under the log guard `LogClosedAt`, that a pointer byte read there whose id is
in `R` be `RelocAid`. This file gives the instance and the mutation on a real program, at the table
the glue uses (`RelocTestAA.F0 p`), with `R := relocR p (F0 p)` for the instance.

The program is `docs/hypotheses/aa-oracle-indep/mut_slot_intload2.ll`, `mut_slot_intload.ll` with
both heap pointers read back through one slot:
`%p = malloc(8)`, `%q = malloc(8)`, `%s = alloca ptr, align 8`, `store ptr %p, ptr %s`,
`%i = load i64, ptr %s`, `store ptr %q, ptr %s`, `%j = load i64, ptr %s`, … . Vellvm puts `%q`'s
block 8 bytes after `%p`'s (`F6Mutations.nk8_after`), so exactly one of the two blocks is at
`8 mod 16`, and each load head reads one block's pointer bytes.

- `msi2_heads_at` (per entry): both load heads are reached at table `e.1`, `LogClosedAt` holds at
  both, and the read byte at `%s`'s address is the stored pointer's byte `0`, whose id is logged with
  its `malloc` entry; `msi2_split_at` splits on which block is at `8 mod 16`.
- `msi2_relocLoad_F0` (**instance**): at `F0`, a reached load head whose read byte carries an id
  `a` with `relocR p (F0 p) a` and `RelocAid x a` (the head of the relocated block), under the guard.
  So `LoadLinkHead (relocR p (F0 p))`'s premises are all met at a reached head with non-empty `R`, and
  its conclusion holds there.
- `not_loadLinkHead_msi2_F0` (**mutation**): at `F0`, the other load head reads an id `a` that is
  logged at `x` (by its `malloc`) but not `RelocAid x a` (its base is `0 mod 16`), and
  `LoadLinkHead (· = a)` fails. A set containing a logged unrelocated id breaks the link at a reached,
  log-closed head, so the link is not trivially true.

The program's `.v.ast` corresponds to `mut_slot_intload.v.ast` with the extra store and load and the
source positions of the new `.ll`. `lower_msi2` and `inF6_msi2` check it as a Vellvm program.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.RelF6.ReadersAALiftReached

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `docs/hypotheses/aa-oracle-indep/mut_slot_intload2.ll` -/

def msi2P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/mut_slot_intload2.v.ast"
def msi2V : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/mut_slot_intload2.v.ast"
def msi2M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/mut_slot_intload2.ll"
theorem inF6_msi2 : Equiv.Fragment.InF6 msi2P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_msi2 : lower msi2P = msi2V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs msi2P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs msi2P) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs msi2P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs msi2P = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, msi2P, msi2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_msi2 : CorrP msi2P msi2M :=
  ⟨lower_msi2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end Equiv.Whole.RelF6.ReadersAALiftReached

namespace Equiv.Whole.RelF6.ReadersAALiftReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocSinkF6LoadPuts (ptrT a8Log vstep6_alloca8 read_store_ptr read_store_ptr_inv
  sId_ne_qId sId_ne_pId hv_ptr allocaS loadIS)
open Equiv.Whole.RunHypF3Reach (store_step al8)
open Equiv.Whole.RelocTestAA (relocR F0 F0_spec)
open Equiv.Whole.F6FullAA (RelocAid)
open Equiv.Whole.F6FullAAExamples (relocAid_mLog)
open Equiv.Whole.LogClosedAtExamples (reach6_of_entry entry_abE_at read_malloc8)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

def msi2Df : definition dtyp (cfg dtyp) := msi2V.m_definitions[0]!
def msi2B0 : block dtyp := (blks (df_instrs msi2Df))[0]!

set_option maxRecDepth 10000 in
theorem msi2_facts : msi2V.m_definitions = [msi2Df] ∧ msi2V.m_globals = [] ∧
    RM.find (init (df_instrs msi2Df)) (ocfg_map (blks (df_instrs msi2Df))) = some msi2B0 ∧
    df_args msi2Df = [] := by
  refine ⟨by unfold msi2Df msi2V; rfl, by unfold msi2V; rfl, rfl, by unfold msi2Df msi2V; rfl⟩

set_option maxRecDepth 100000 in
theorem modF4_msi2 : Equiv.Ops.MemInvInitF4.ModF4 (lower msi2P) msi2M where
  globals := by rw [lower_msi2]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_msi2]; decide +kernel
  nodup := by rw [lower_msi2]; decide +kernel
  noKernel := by decide +kernel

/-- `%j`. -/
abbrev jId : raw_id := Name (string% "j")
/-- `store ptr %p, ptr %s, align 8`. -/
abbrev storePS (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (ptrT, EXP_Ident (ID_Local pId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), m)
/-- `store ptr %q, ptr %s, align 8`. -/
abbrev storeQS1 (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local qId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), m)
/-- `%j = load i64, ptr %s, align 8`. -/
abbrev loadJS (m : List (metadata dtyp)) : VInstrT :=
  ((IId jId, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), m)

set_option maxRecDepth 10000 in
/-- `@main`'s entry block: two `malloc(8)`s, the slot, and the two store/load pairs. -/
theorem msi2_code : ∃ m1 m2 mA mS mL mS' mL' c, msi2B0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: allocaS mA :: storePS mS :: loadIS mL :: storeQS1 mS' ::
      loadJS mL' :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧
    Equiv.Corr.loadMdNone mL = true ∧ Equiv.Corr.loadMdNone mL' = true := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

end Equiv.Whole.RelF6.ReadersAALiftReached

/-! ## The walk to the two load heads, the instance and the mutation -/

namespace Equiv.Whole.RelF6.ReadersAALiftReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AARelocSinkF6LoadPuts (ptrT)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocSinkF6LoadPuts (a8Log read_store_ptr sId_ne_qId sId_ne_pId hv_ptr allocaS loadIS)
open Equiv.Whole.RunHypF3Reach (store_step al8 alloca_step alloca_al)
open Equiv.Whole.RelocTestAA (relocR F0 F0_spec)
open Equiv.Whole.F6FullAA (RelocAid)
open Equiv.Whole.F6FullAAExamples (relocAid_mLog)
open Equiv.Whole.LogClosedAtExamples (reach6_of_entry entry_abE_at read_malloc8)

theorem ptr_bytes_i64 (pq : Vellvm.Semantics.Interfaces.Pointer.ptr) : ∃ i, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue
    (baseBytes DTYPE_Pointer (DVALUE_Pointer pq)) tI64 =
      Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 64 i)) := by
  rw [baseBytes, ss_ptr]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Equiv.Ops.baseGen]
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  have h8 : (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base (DTYPE_I 64))).toNat = 8 := by
    decide +kernel
  simp only [Equiv.Ops.vtake_eq, h8, List.take, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_int]
  exact ⟨_, rfl⟩

theorem load_ptr_as_i64 (σ : state) (ab : Z) (aidb : N) (pq : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∃ i, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load tI64 (DVALUE_Base (DVALUE_Pointer (ab, some [aidb])))))
      (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer pq)))) =
      Ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer pq))),
        DVALUE_Base (DVALUE_I 64 i)) := by
  generalize hbb : baseBytes DTYPE_Pointer (DVALUE_Pointer pq) = bb
  have hlen : bb.length = 8 := by rw [← hbb, baseBytes, List.length_map, List.length_range, ss_ptr]
  generalize hσ7 : Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt bb) = σ7
  have hrd : ∀ (k : Nat) (hk : k < 8), read_byte_raw_mem (Equiv.Ops.memV σ7) (Z.ofInt (ab.toInt + k)) =
      some (bb[k]'(by omega), some aidb) := by
    intro k hk
    rw [← hσ7]
    show read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt bb) _ = _
    rw [Equiv.Ops.find_setRange]
    split
    · simp only [Z.toInt_ofInt, Option.some.injEq, Prod.mk.injEq, and_true]
      congr 1; omega
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt]; omega) hn
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ7 ab aidb
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp tI64)
    (fun k hk => ⟨_, hrd k (by rw [ss_i64] at hk; exact hk)⟩)
  have hvbs : vbs = bb := by
    apply List.ext_getElem (by rw [hl, ss_i64, hlen])
    intro k h1 h2
    have h := hv k (by rw [← hl]; exact h1)
    rw [hrd k (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  obtain ⟨i, hi⟩ := ptr_bytes_i64 pq
  rw [hbb] at hi
  refine ⟨i, ?_⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load tI64 (Equiv.Ops.vptr (ab, some [aidb])))) σ7) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree ((fun v => (σ7, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bb tI64) = _
  rw [hi]; rfl

/-- Memory whose logged-set-owned bytes carry only ids of the set. -/
def MemGood (S : N → Prop) (M : Vellvm.Semantics.Implementations.Memory.memory) : Prop :=
  ∀ a mb aid0, read_byte_raw_mem M a = some (mb, some aid0) → S aid0 → ∀ aid ∈ GlueF4.mbAids mb, S aid

theorem memGood_setRange {S : N → Prop} {M : Vellvm.Semantics.Implementations.Memory.memory} (hM : MemGood S M)
    (aidb : N) (ab : Z) (b : Z) (aid : N) (hS : S aid) :
    MemGood S (Equiv.Ops.setRange M aidb ab.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (b, some [aid])))) := by
  intro a mb aid0 h h0 x hx
  rw [Equiv.Ops.find_setRange] at h
  split at h
  · injection h with h; injection h with h1 h2; subst h1
    simp only [baseBytes, List.getElem_map, List.getElem_range, Equiv.Ops.baseGen, GlueF4.mbAids,
      Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at hx
    subst hx; exact hS
  · exact hM a mb aid0 h h0 x hx


theorem logG_msi2 (x : VPos) (aid : N) : GlueF4.logG (lower msi2P) x aid = x.log aid := by
  have hgl : (lower msi2P).m_globals = [] := by rw [lower_msi2]; exact msi2_facts.2.1
  simp [GlueF4.logG, GlueF4.globalLogE, hgl]

theorem msi2_lc (x : VPos) {ins : VInstrT} {c : code dtyp} (hc : x.top.code = ins :: c)
    (hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v, (x.log aid).isSome = true)
    (hmem : MemGood (fun a => (x.log a).isSome = true) (Equiv.Ops.memV x.st.1)) :
    AALogClosed.LogClosedAt (lower msi2P) x :=
  AALogClosed.logClosedAt_of_pair (ex := none) hc (fun _ h => by cases h)
    ⟨fun i v hv _ aid ha => by rw [logG_msi2]; exact hloc i v hv aid ha,
     fun a mb aid0 h0 h1 aid ha => by
      rw [logG_msi2] at h1 ⊢; exact hmem a mb aid0 h0 h1 aid ha⟩

theorem locals_add {S : N → Prop} {L : rmap dvalue} (y : raw_id) (v0 : dvalue) (h0 : ∀ aid ∈ RelF3.dvAids v0, S aid)
    (hL : ∀ i v, Maps.lookup i L = some v → ∀ aid ∈ RelF3.dvAids v, S aid) :
    ∀ i v, Maps.lookup i (Maps.add y v0 L) = some v → ∀ aid ∈ RelF3.dvAids v, S aid := by
  intro i v hv
  rw [Equiv.Sim.RMLaw.lookup_add] at hv
  split at hv
  · cases hv; exact h0
  · exact hL i v hv

theorem dvAids_ptr {S : N → Prop} (b : Z) (a : N) (h : S a) :
    ∀ aid ∈ RelF3.dvAids (DVALUE_Base (DVALUE_Pointer (b, some [a]))), S aid := by
  intro aid ha
  simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
  subst ha; exact h

theorem iId_ne_sId : iId ≠ sId := by decide +kernel
theorem iId_ne_qId : iId ≠ qId := by decide +kernel

set_option maxRecDepth 100000 in
theorem msi2_heads_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 msi2P e) :
    ∃ (x4 x6 : VPos) (mL mL' : List (metadata dtyp)) (c4 c6 : code dtyp) (ab : Z) (aidS aP aQ : N) (bP bQ : Z),
    Reach6 msi2P e.1 x4 ∧ Reach6 msi2P e.1 x6 ∧
    x4.top.code = loadIS mL :: c4 ∧ x6.top.code = loadJS mL' :: c6 ∧
    AALogClosed.LogClosedAt (lower msi2P) x4 ∧ AALogClosed.LogClosedAt (lower msi2P) x6 ∧
    Maps.lookup sId (locals x4.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))) ∧
    Maps.lookup sId (locals x6.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))) ∧
    read_byte_raw_mem (F6.vmem x4.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (bP, some [aP]) (N.ofNat 0), some aidS) ∧
    read_byte_raw_mem (F6.vmem x6.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (bQ, some [aQ]) (N.ofNat 0), some aidS) ∧
    x4.log aP = some (mLog bP) ∧ x6.log aQ = some (mLog bQ) ∧
    (8:Int) ∣ bP.toInt ∧ bQ.toInt = bP.toInt + 8 ∧
    (bP.toInt % 16 = 8 → relocR msi2P e.1 aP) ∧ (bQ.toInt % 16 = 8 → relocR msi2P e.1 aQ) := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := msi2_facts
  obtain ⟨m1, m2, mA, mS, mL, mS', mL', c, hcode, hm1, hm2, hmd, hmd'⟩ := msi2_code
  obtain ⟨hx, hAB, hlog, hloc⟩ := entry_abE_at msi2P msi2M msi2Df msi2B0
    modF4_msi2 (by rw [lower_msi2]; decide +kernel) (by rw [lower_msi2]; decide +kernel)
    (by rw [lower_msi2, hgl]; decide) (by rw [lower_msi2, hgl]; decide)
    (F6.nodup_of_inF6 inF6_msi2)
    (by rw [lower_msi2, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold msi2Df msi2V; rfl) hargs hfind he
  have hR0 := reach6_of_entry he
  have hxc : e.2.2.2.2.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: allocaS mA :: storePS mS ::
      loadIS mL :: storeQS1 mS' :: loadJS mL' :: c := by rw [hx, hcode]
  -- `%p = malloc(8)`, `%q = malloc(8)`
  have st1 := vstep6_malloc8 (lower msi2P) e.1 e.2.2.2.2 pId m1 hm1 _ hxc
  let x1 := mallocPos e.2.2.2.2 pId
    (mallocI8 qId m2 :: allocaS mA :: storePS mS :: loadIS mL :: storeQS1 mS' :: loadJS mL' :: c)
  have st2 := vstep6_malloc8 (lower msi2P) e.1 x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (allocaS mA :: storePS mS :: loadIS mL :: storeQS1 mS' :: loadJS mL' :: c)
  have hR1 : Reach6 msi2P e.1 x1 := Reach6.steps hR0 (.step st1 (.refl _))
  have hn0 : e.2.2.2.2.st.1.state_provenance.toNat < (np8 e.2.2.2.2.st).toNat :=
    Equiv.Ops.next_provenance_toNat_gt _
  have hn1 : (np8 x1.st).toNat = (np8 e.2.2.2.2.st).toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hn2 : (np8 x2.st).toNat = (np8 x1.st).toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have ne01 : np8 e.2.2.2.2.st ≠ np8 x1.st := fun h => by have := congrArg N.toNat h; omega
  have ne02 : np8 e.2.2.2.2.st ≠ np8 x2.st := fun h => by have := congrArg N.toNat h; omega
  have ne12 : np8 x1.st ≠ np8 x2.st := fun h => by have := congrArg N.toNat h; omega
  -- `%s = alloca ptr, align 8`
  have hdvd : (8:Int) ∣ (nk8 x2.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  let σ3 := Equiv.Bridge.VState.allocStack
    { state_memory_stack := x2.st.1.state_memory_stack, state_provenance := np8 x2.st } (np8 x2.st) (nk8 x2.st)
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes ptrT)))
  let s3 : FusedS := withLocals (σ3, x2.st.2)
    (Maps.add sId (DVALUE_Base (DVALUE_Pointer (nk8 x2.st, some [np8 x2.st]))) (locals x2.st))
  let log3 : N → Option LogE := fun a => if a = np8 x2.st then some (a8Log ptrT (nk8 x2.st)) else x2.log a
  have st3 : VStep6 (lower msi2P) e.1 x2
      ⟨{ x2.top with code := storePS mS :: loadIS mL :: storeQS1 mS' :: loadJS mL' :: c }, x2.callers, s3, log3⟩ :=
    vstep6_instr x2.top _ _ x2.callers x2.st s3 x2.log log3 rfl rfl
      (alloca_step e.1 sId ptrT [al8] mA x2.top.va rfl x2.st _ _ (alloca_al ptrT 8 x2.st.1 hv_ptr))
      ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hown3 : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ3) (Z.ofInt ((nk8 x2.st).toInt + i)) = some (mb, some (np8 x2.st)) := by
    intro i hi
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _
    rw [Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      have hi' : i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat := hi
      exfalso; apply hn
      simp only [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]
      omega
  -- `store ptr %p, ptr %s`
  have hp3 : Maps.lookup pId (locals s3) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]))) := by
    show Maps.lookup pId (Maps.add sId _ (locals (malloc8St x1.st qId))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ sId_ne_pId, lookup_malloc8_ne _ _ _ AASinkExamples.qId_ne_pId]
    exact lookup_malloc8 _ _
  have hs3 : Maps.lookup sId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (nk8 x2.st, some [np8 x2.st]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let σ4 := Equiv.Ops.VState.setMem σ3 (Equiv.Ops.setRange (Equiv.Ops.memV σ3) (np8 x2.st) (nk8 x2.st).toInt
    (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]))))
  have hrun4 : RunsTo e.1 (denote_instr (storePS mS) x2.top.va) s3 () (σ4, s3.2) :=
    store_step e.1 0 ptrT ptrT (EXP_Ident (ID_Local pId)) (EXP_Ident (ID_Local sId)) [al8] mS x2.top.va s3 _
      (nk8 x2.st, some [np8 x2.st]) _ hp3 hs3 (hal8 _ _ hdvd)
      (store_base_eq DTYPE_Pointer _ σ3 (nk8 x2.st) (np8 x2.st) hown3)
  have st4 := vstep6_instr (q := lower msi2P) (F := e.1)
    { x2.top with code := storePS mS :: loadIS mL :: storeQS1 mS' :: loadJS mL' :: c } _
    (loadIS mL :: storeQS1 mS' :: loadJS mL' :: c) x2.callers s3 (σ4, s3.2) log3 log3 rfl rfl hrun4 rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ x2.top with code := loadIS mL :: storeQS1 mS' :: loadJS mL' :: c }, x2.callers, (σ4, s3.2), log3⟩
  have hR4 : Reach6 msi2P e.1 x4 := Reach6.steps hR0 (.step st1 (.step st2 (.step st3 (.step st4 (.refl _)))))
  -- `%i = load i64, ptr %s`
  obtain ⟨i1, hld1⟩ := load_ptr_as_i64 σ3 (nk8 x2.st) (np8 x2.st) (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st])
  have hrun5 : RunsTo e.1 (denote_instr (loadIS mL) x2.top.va) (σ4, s3.2) ()
      (withLocals (σ4, s3.2) (Maps.add iId (DVALUE_Base (DVALUE_I 64 i1)) (locals s3))) :=
    RunHypF3frExamples.load_step e.1 iId tI64 ptrT (EXP_Ident (ID_Local sId)) [al8] mL x2.top.va
    (σ4, s3.2) _ _ σ4 hmd hs3 (hal8 _ _ hdvd _) hld1
  let s5 : FusedS := withLocals (σ4, s3.2) (Maps.add iId (DVALUE_Base (DVALUE_I 64 i1)) (locals s3))
  have st5 : VStep6 (lower msi2P) e.1 x4
      ⟨{ x2.top with code := storeQS1 mS' :: loadJS mL' :: c }, x2.callers, s5, log3⟩ :=
    vstep6_instr x4.top _ _ x2.callers x4.st s5 log3 log3 rfl rfl hrun5 rfl ⟨rfl, rfl⟩ rfl
  -- `store ptr %q, ptr %s`
  have hq5 : Maps.lookup qId (locals s5) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) := by
    show Maps.lookup qId (Maps.add iId _ (Maps.add sId _ (locals (malloc8St x1.st qId)))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ iId_ne_qId, Equiv.Sim.RMLaw.lookup_add_ne _ _ sId_ne_qId]
    exact lookup_malloc8 _ _
  have hs5 : Maps.lookup sId (locals s5) = some (DVALUE_Base (DVALUE_Pointer (nk8 x2.st, some [np8 x2.st]))) := by
    show Maps.lookup sId (Maps.add iId _ (locals s3)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ iId_ne_sId]; exact hs3
  have hown5 : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ4) (Z.ofInt ((nk8 x2.st).toInt + i)) = some (mb, some (np8 x2.st)) := by
    intro i hi
    rw [ss_ptr] at hi
    exact ⟨_, read_store_ptr σ3 (np8 x2.st) (nk8 x2.st) _ i hi⟩
  let σ6 := Equiv.Ops.VState.setMem σ4 (Equiv.Ops.setRange (Equiv.Ops.memV σ4) (np8 x2.st) (nk8 x2.st).toInt
    (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))))
  have hrun6 : RunsTo e.1 (denote_instr (storeQS1 mS') x2.top.va) s5 () (σ6, s5.2) :=
    store_step e.1 1 ptrT ptrT (EXP_Ident (ID_Local qId)) (EXP_Ident (ID_Local sId)) [al8] mS' x2.top.va s5 _
      (nk8 x2.st, some [np8 x2.st]) _ hq5 hs5 (hal8 _ _ hdvd)
      (store_base_eq DTYPE_Pointer _ σ4 (nk8 x2.st) (np8 x2.st) hown5)
  have st6 := vstep6_instr (q := lower msi2P) (F := e.1)
    { x2.top with code := storeQS1 mS' :: loadJS mL' :: c } _
    (loadJS mL' :: c) x2.callers s5 (σ6, s5.2) log3 log3 rfl rfl hrun6 rfl ⟨rfl, rfl⟩ rfl
  let x6 : VPos := ⟨{ x2.top with code := loadJS mL' :: c }, x2.callers, (σ6, s5.2), log3⟩
  have hR6 : Reach6 msi2P e.1 x6 := Reach6.steps hR4 (.step st5 (.step st6 (.refl _)))
  -- the log
  have hlP : log3 (np8 e.2.2.2.2.st) = some (mLog (nk8 e.2.2.2.2.st)) := by
    show (if np8 e.2.2.2.2.st = np8 x2.st then _ else if np8 e.2.2.2.2.st = np8 x1.st then _ else
      if np8 e.2.2.2.2.st = np8 e.2.2.2.2.st then _ else _) = _
    rw [if_neg ne02, if_neg ne01, if_pos rfl]
  have hlQ : log3 (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if np8 x1.st = np8 x2.st then _ else if np8 x1.st = np8 x1.st then _ else _) = _
    rw [if_neg ne12, if_pos rfl]
  have hlS : log3 (np8 x2.st) = some (a8Log ptrT (nk8 x2.st)) := by
    show (if np8 x2.st = np8 x2.st then _ else _) = _
    rw [if_pos rfl]
  let S : N → Prop := fun a => (log3 a).isSome = true
  have hSP : S (np8 e.2.2.2.2.st) := by show (log3 _).isSome = true; rw [hlP]; rfl
  have hSQ : S (np8 x1.st) := by show (log3 _).isSome = true; rw [hlQ]; rfl
  have hSS : S (np8 x2.st) := by show (log3 _).isSome = true; rw [hlS]; rfl
  have hS3 : ∀ a, S a → a = np8 x2.st ∨ a = np8 x1.st ∨ a = np8 e.2.2.2.2.st := by
    intro a h
    by_cases h2 : a = np8 x2.st
    · exact .inl h2
    by_cases h1 : a = np8 x1.st
    · exact .inr (.inl h1)
    by_cases h0 : a = np8 e.2.2.2.2.st
    · exact .inr (.inr h0)
    exfalso
    have : log3 a = none := by
      show (if a = np8 x2.st then _ else if a = np8 x1.st then _ else
        if a = np8 e.2.2.2.2.st then _ else e.2.2.2.2.log a) = none
      rw [if_neg h2, if_neg h1, if_neg h0, hlog]
    have h' : (log3 a).isSome = true := h
    rw [this] at h'; cases h'
  -- the memory
  have hG2 : MemGood S (Equiv.Ops.memV x2.st.1) := by
    intro a mb aid0 h h0 aid ha
    rcases read_malloc8 x1.st qId a mb (some aid0) h with ⟨-, hm⟩ | h1
    · rw [hm] at ha; cases ha
    rcases read_malloc8 e.2.2.2.2.st pId a mb (some aid0) h1 with ⟨-, hm⟩ | h0'
    · rw [hm] at ha; cases ha
    have hb := hAB a mb aid0 h0'
    rcases hS3 aid0 h0 with rfl | rfl | rfl <;> omega
  have hG3 : MemGood S (Equiv.Ops.memV σ3) := by
    intro a mb aid0 h h0 aid ha
    have h' : read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := x2.st.1.state_memory_stack, state_provenance := np8 x2.st } (np8 x2.st) (nk8 x2.st)
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes ptrT))))) a =
        some (mb, some aid0) := h
    rw [Equiv.Ops.MainEntryF4.read_alloc] at h'
    split at h'
    · injection h' with h'; injection h' with h1 h2; subst h1
      rw [Equiv.Whole.RelF4.mbAids_of_mem_poison (List.getElem_mem _)] at ha; cases ha
    · exact hG2 a mb aid0 h' h0 aid ha
  have hG4 : MemGood S (Equiv.Ops.memV σ4) :=
    memGood_setRange hG3 (np8 x2.st) (nk8 x2.st) _ _ hSP
  have hG6 : MemGood S (Equiv.Ops.memV σ6) :=
    memGood_setRange hG4 (np8 x2.st) (nk8 x2.st) _ _ hSQ
  -- the locals
  have hL0 : ∀ i v, Maps.lookup i (locals e.2.2.2.2.st) = some v → ∀ aid ∈ RelF3.dvAids v, S aid := by
    intro i v hv; rw [hloc] at hv; cases hv
  have hL3 : ∀ i v, Maps.lookup i (locals s3) = some v → ∀ aid ∈ RelF3.dvAids v, S aid :=
    locals_add _ _ (dvAids_ptr _ _ hSS) (locals_add _ _ (dvAids_ptr _ _ hSQ) (locals_add _ _ (dvAids_ptr _ _ hSP) hL0))
  have hL5 : ∀ i v, Maps.lookup i (locals s5) = some v → ∀ aid ∈ RelF3.dvAids v, S aid :=
    locals_add _ _ (fun aid h => by simp [RelF3.dvAids] at h) hL3
  have hLC4 : AALogClosed.LogClosedAt (lower msi2P) x4 := msi2_lc x4 rfl hL3 hG4
  have hLC6 : AALogClosed.LogClosedAt (lower msi2P) x6 := msi2_lc x6 rfl hL5 hG6
  have h8 := nk8_after e.2.2.2.2.st pId
  refine ⟨x4, x6, mL, mL', _, _, nk8 x2.st, np8 x2.st, np8 e.2.2.2.2.st, np8 x1.st, nk8 e.2.2.2.2.st, nk8 x1.st,
    hR4, hR6, rfl, rfl, hLC4, hLC6, hs3, hs5,
    read_store_ptr σ3 (np8 x2.st) (nk8 x2.st) _ 0 (by decide),
    read_store_ptr σ4 (np8 x2.st) (nk8 x2.st) _ 0 (by decide), hlP, hlQ,
    Equiv.Whole.RunHypF3frExamples.nk_dvd8 _, h8, fun h => ?_, fun h => ?_⟩
  · exact ⟨e.2.2.2.2, hR0, RelocTestAA.Examples.headMalloc_mallocI8 hxc, rfl,
      by show (nk8 e.2.2.2.2.st).toInt % 16 = 8; exact h⟩
  · exact ⟨x1, hR1, RelocTestAA.Examples.headMalloc_mallocI8 (mi := m2) rfl, rfl,
      by show (nk8 x1.st).toInt % 16 = 8; exact h⟩


open Equiv.Whole.RelF6.ReadersAALift (LoadLinkHead) in
/-- The `LoadLinkHead R` conclusion at one of `mut_slot_intload2.ll`'s `load i64, ptr %s` heads. -/
theorem relocAid_of_loadLink {R : N → Prop} {F : FTab} (h : LoadLinkHead R msi2P F) (x : VPos) (id : raw_id)
    (mL : List (metadata dtyp)) (c : code dtyp) (ab : Z) (aidS a : N) (b : Z)
    (hR : Reach6 msi2P F x) (hLC : AALogClosed.LogClosedAt (lower msi2P) x)
    (hc : x.top.code = ((IId id, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), mL) :: c)
    (hs : Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))))
    (hrd : read_byte_raw_mem (F6.vmem x.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (b, some [a]) (N.ofNat 0), some aidS)) (hRa : R a) : RelocAid x a :=
  h x id tI64 ptrT (EXP_Ident (ID_Local sId)) [al8] mL c ab aidS hR hLC hc (by decide)
    (fun r _ k => VRun_atom r _ _ k _ _ hs) 0 (by rw [ss_i64]; decide) _ _ hrd a rfl hRa

theorem not_relocAid_mLog (x : VPos) (a : N) (b : Z) (hl : x.log a = some (mLog b))
    (h : ¬ b.toInt % 16 = 8) : ¬ RelocAid x a := by
  rintro ⟨le, hle, -, hm⟩
  rw [hl] at hle; cases hle
  exact h hm

/-- **Per entry**: at the chosen entry's table, one load head reads a relocated block in
`relocR msi2P e.1` (where `RelocAid` holds), and the other reads a logged block that is not
`RelocAid`. -/
theorem msi2_split_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 msi2P e) :
    ∃ (xr xu : VPos) (ir iu : raw_id) (mr mu : List (metadata dtyp)) (cr cu : code dtyp) (ab : Z)
      (aidS ar au : N) (br bu : Z),
    Reach6 msi2P e.1 xr ∧ AALogClosed.LogClosedAt (lower msi2P) xr ∧
    xr.top.code = ((IId ir, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), mr) :: cr ∧
    Maps.lookup sId (locals xr.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))) ∧
    read_byte_raw_mem (F6.vmem xr.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (br, some [ar]) (N.ofNat 0), some aidS) ∧
    relocR msi2P e.1 ar ∧ RelocAid xr ar ∧
    Reach6 msi2P e.1 xu ∧ AALogClosed.LogClosedAt (lower msi2P) xu ∧
    xu.top.code = ((IId iu, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), mu) :: cu ∧
    Maps.lookup sId (locals xu.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))) ∧
    read_byte_raw_mem (F6.vmem xu.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (bu, some [au]) (N.ofNat 0), some aidS) ∧
    (xu.log au).isSome = true ∧ ¬ RelocAid xu au ∧ (ir = iId ∨ ir = jId) ∧ (iu = iId ∨ iu = jId) := by
  obtain ⟨x4, x6, mL, mL', c4, c6, ab, aidS, aP, aQ, bP, bQ, hR4, hR6, hc4, hc6, hLC4, hLC6, hs4, hs6,
    hrd4, hrd6, hlP, hlQ, h8, hPQ, hrP, hrQ⟩ := msi2_heads_at he
  by_cases h : bP.toInt % 16 = 8
  · refine ⟨x4, x6, iId, jId, mL, mL', c4, c6, ab, aidS, aP, aQ, bP, bQ, hR4, hLC4, hc4, hs4, hrd4, hrP h,
      relocAid_mLog x4 aP bP hlP h8 (by omega), hR6, hLC6, hc6, hs6, hrd6, by rw [hlQ]; rfl,
      not_relocAid_mLog x6 aQ bQ hlQ (by omega), .inl rfl, .inr rfl⟩
  · refine ⟨x6, x4, jId, iId, mL', mL, c6, c4, ab, aidS, aQ, aP, bQ, bP, hR6, hLC6, hc6, hs6, hrd6, hrQ (by omega),
      relocAid_mLog x6 aQ bQ hlQ (by omega) (by omega), hR4, hLC4, hc4, hs4, hrd4, by rw [hlP]; rfl,
      not_relocAid_mLog x4 aP bP hlP h, .inr rfl, .inl rfl⟩

/-- `mut_slot_intload2.ll`'s run has an entry. -/
theorem msi2_entry : ∃ e, Entry6 msi2P e := by
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry msi2P msi2M msi2Df msi2B0
    modF4_msi2 (by rw [lower_msi2]; decide +kernel) (by rw [lower_msi2]; decide +kernel)
    (by rw [lower_msi2, msi2_facts.2.1]; decide) (by rw [lower_msi2, msi2_facts.2.1]; decide)
    (by rw [lower_msi2, msi2_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold msi2Df msi2V; rfl) msi2_facts.2.2.2 msi2_facts.2.2.1
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

open Equiv.Whole.RelF6.ReadersAALift (LoadLinkHead) in
/-- **Instance (`hFHR` at `F0`)**: a reached, log-closed `load i64, ptr %s` head of
`mut_slot_intload2.ll` at table `F0 msi2P`, whose loaded byte is a fragment of a pointer into a
block `a ∈ relocR msi2P (F0 msi2P)`. Every premise of `LoadLinkHead (relocR msi2P (F0 msi2P))` holds
there, and so does its conclusion `RelocAid x a`. -/
theorem msi2_relocLoad_F0 : ∃ (x : VPos) (id : raw_id) (mL : List (metadata dtyp)) (c : code dtyp) (ab : Z)
      (aidS a : N) (b : Z),
    Reach6 msi2P (F0 msi2P) x ∧ AALogClosed.LogClosedAt (lower msi2P) x ∧
    x.top.code = ((IId id, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), mL) :: c ∧
    Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidS]))) ∧
    read_byte_raw_mem (F6.vmem x.st.1) (Z.ofInt (ab.toInt + ((0:Nat):Int))) =
      some (BYTE_Pointer (b, some [a]) (N.ofNat 0), some aidS) ∧
    relocR msi2P (F0 msi2P) a ∧ RelocAid x a := by
  obtain ⟨he, hF⟩ := F0_spec msi2_entry
  rw [← hF]
  obtain ⟨x, -, i, -, m, -, c, -, ab, aidS, a, -, b, -, hR, hLC, hc, hs, hrd, hr, hA, -⟩ := msi2_split_at he
  exact ⟨x, i, m, c, ab, aidS, a, b, hR, hLC, hc, hs, hrd, hr, hA⟩

open Equiv.Whole.RelF6.ReadersAALift (LoadLinkHead) in
/-- **Mutation (`hFHR` at `F0`)**: on the same run, at the other `load i64, ptr %s` head, the
loaded fragment points into a logged block `a` that is not `RelocAid`; `LoadLinkHead (· = a)` fails
there. -/
theorem not_loadLinkHead_msi2_F0 : ∃ (a : N) (x : VPos), Reach6 msi2P (F0 msi2P) x ∧
    (∃ mL c, x.top.code = loadIS mL :: c ∨ x.top.code = loadJS mL :: c) ∧
    (x.log a).isSome = true ∧ ¬ RelocAid x a ∧ ¬ LoadLinkHead (· = a) msi2P (F0 msi2P) := by
  obtain ⟨he, hF⟩ := F0_spec msi2_entry
  obtain ⟨-, x, -, i, -, m, -, c, ab, aidS, -, a, -, b, -, -, -, -, -, -, -, hR, hLC, hc, hs, hrd, hl, hN, -, hi⟩ :=
    msi2_split_at he
  rw [hF] at hR
  refine ⟨a, x, hR, ?_, hl, hN, fun h => hN (relocAid_of_loadLink h x i m c ab aidS a b hR hLC hc hs hrd rfl)⟩
  rcases hi with rfl | rfl
  · exact ⟨m, c, .inl hc⟩
  · exact ⟨m, c, .inr hc⟩

end Equiv.Whole.RelF6.ReadersAALiftReached
