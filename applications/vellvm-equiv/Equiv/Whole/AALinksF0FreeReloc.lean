import Equiv.Whole.AALinksF0FreeReached
import Equiv.Whole.RunHypF3Flags23
import Equiv.Whole.AARelocSinkF6Cascade

/-!
# zw with a non-empty `relocR`

The non-empty-`relocR` case of `AALinksF0FreeReached`. Program:
`%s = alloca i64, align 16`, `%r = malloc(8)` (relocated), `%m = malloc(8)` (the zw block),
`%mi = ptrtoint %m`, `%n = sub 0, %mi`, `%z = gep i8 %m, %n`, `free(%z)`, `ret 0`.

This file:
- program load, `lower`, `CorrP`, `ModF4`, code facts;
- key facts: `nk_after_allocStack` (the next key after an `allocStack` at the next key)
  and `nk8_after_alloca16` (after `alloca i64, align 16`, the next 8-key is `K + 8` with `16 ∣ K`),
  plus the `alloca` step `vstep6_allocaS`;
- the reached walk: `zr_free0_reached_at` (per entry) and `zr_free0_reached_F0` (at the
  glue's table `F0 zrP`). The zero-address `free` of `%m`'s block `aM` is reached with
  `LogClosedAt`, while `%r`'s block `aR` is in `relocR zrP (F0 zrP)` (base `8 mod 16`) and `aM` is
  not (base `0 mod 16`): `relocR` is non-empty at the head;
- conditional on `RunHypF6AA zrP`: `zr_free0_hZR_F0` (`hZR_F0_bad` applied at the head) and
  the mutation `zr_free0_not_freeZeroOk` (`R := relocR ∪ {aM}` breaks `FreeZeroOk`).

The run hypotheses (`RunHypF6AA zrP`: `HeadOkAA` at the 8 heads, `notBadPlaceInit`,
`NoRelocObs`) are `AALinksF0FreeRelocRun.runHypF6AA_zr`; `AALinksF0FreeRelocRun.zr_free0_hZR_F0'`
is `zr_free0_hZR_F0` unconditional.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0FreeReloc
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

def zrP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f6-freezero/zw_gep_malloc_reloc.v.ast"
def zrV : VProg := vellvm_prog% "docs/hypotheses/f6-freezero/zw_gep_malloc_reloc.v.ast"
def zrM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f6-freezero/zw_gep_malloc_reloc.ll"

theorem inF6_zr : Equiv.Fragment.InF6 zrP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_zr : lower zrP = zrV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs zrP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs zrP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs zrP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs zrP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, zrP, zrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_zr : CorrP zrP zrM :=
  ⟨lower_zr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def zrDf : definition dtyp (cfg dtyp) := zrV.m_definitions[0]!
def zrB0 : block dtyp := (blks (df_instrs zrDf))[0]!

end Equiv.Whole.AALinksF0FreeReloc

namespace Equiv.Whole.AALinksF0FreeReloc
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (p2i)
open Equiv.Whole.AARelocSinkF6 (ptrT zId freeI)
open Equiv.Whole.AALinksF0FreeReached (mId miId nId i64 subN gepZn)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 10000 in
theorem zr_facts : zrV.m_definitions = [zrDf] ∧ zrV.m_globals = [] ∧
    RM.find (init (df_instrs zrDf)) (ocfg_map (blks (df_instrs zrDf))) = some zrB0 ∧
    df_args zrDf = [] := by
  refine ⟨by unfold zrDf zrV; rfl, by unfold zrV; rfl, rfl, by unfold zrDf zrV; rfl⟩

set_option maxRecDepth 100000 in
theorem modF4_zr : Equiv.Ops.MemInvInitF4.ModF4 (lower zrP) zrM where
  globals := by rw [lower_zr]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_zr]; decide +kernel
  nodup := by rw [lower_zr]; decide +kernel
  noKernel := by decide +kernel

abbrev sId : raw_id := Name (string% "s")
abbrev rId : raw_id := Name (string% "r")
abbrev al16 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D6 Decimal.Nil))))

/-- `%s = alloca i64, align 16`. -/
abbrev allocaS (m : List (metadata dtyp)) : VInstrT :=
  ((IId sId, INSTR_Alloca i64 [al16]), m)

set_option maxRecDepth 10000 in
theorem zr_code : ∃ mA m1 m2 mP mN mG mF c, zrB0.blk_code =
    allocaS mA :: mallocI8 rId m1 :: mallocI8 mId m2 :: p2i miId mId mP :: subN mN :: gepZn mG ::
      freeI 0 zId mF :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

/-! ## Step 2: keys after the align-16 `alloca` -/

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Whole.F6Mutations (nextKey_of_top)

/-- **The next key after an `allocStack` at the next key**: if `K` is the next key of `s` at some
alignment and `bytes` is non-empty, the next key at `al` afterwards is `K + |bytes|` rounded up. -/
theorem nk_after_allocStack (s : Equiv.Bridge.VState) (aid : N) (al0 al : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hn : 0 < bytes.length) :
    (next_key_with_alignment (Equiv.Bridge.VState.allocStack s aid (next_key_with_alignment s.state_memory_stack.Memory_stack_memory al0) bytes).state_memory_stack.Memory_stack_memory al).toInt =
      (LLVM2Lean.IR.alignTo ((next_key_with_alignment s.state_memory_stack.Memory_stack_memory al0).toInt.toNat + bytes.length) al.toNat : Nat) := by
  generalize hK : next_key_with_alignment s.state_memory_stack.Memory_stack_memory al0 = K
  have hpos : 0 < K.toInt := hK ▸ Equiv.Sim.VMainF1.next_key_pos _ _
  have htop := Equiv.Bridge.read_allocStack_in s aid K bytes (bytes.length - 1) (by omega)
  rw [nextKey_of_top _ al (Z.ofInt (K.toInt + ((bytes.length - 1 : Nat) : Int)))]
  · rw [Z.toInt_ofInt, show (K.toInt + ((bytes.length - 1 : Nat) : Int)).toNat + 1 = K.toInt.toNat + bytes.length by omega]
  · show read_byte_raw_mem _ _ ≠ none; rw [htop]; simp
  · rw [Z.toInt_ofInt]; omega
  · intro k hk
    rw [Z.toInt_ofInt]
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ k = Z.ofInt (K.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [Z.toInt_ofInt]; omega
    · have hout := Equiv.Bridge.read_allocStack_out s aid K bytes k (fun j hj he => hin ⟨j, hj, he⟩)
      have hk' : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory k ≠ none := by
        have : read_byte_raw_mem _ k ≠ none := hk
        rw [hout] at this; exact this
      have : k.toInt < K.toInt := hK ▸ Equiv.Sim.VMainF1.lt_next_key _ al0 k hk'
      omega

/-- **After `alloca i64, align 16`**, Vellvm's next 8-aligned key is `K + 8`, where `K` (the
alloca's base) is `0 mod 16`; so the next `malloc(8)` is at `8 mod 16`. -/
theorem nk8_after_alloca16 (σ : Equiv.Bridge.VState) (aid : N) :
    (16 : Int) ∣ (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16).toInt ∧
    (next_key_with_alignment (Equiv.Bridge.VState.allocStack
        { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid
        (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16)
        (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64)))).state_memory_stack.Memory_stack_memory 8).toInt =
      (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16).toInt + 8 := by
  have hd := Equiv.Whole.RunHypF3Flags23.nk_dvd16 σ.state_memory_stack.Memory_stack_memory
  have hpos : 0 < (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16).toInt :=
    Equiv.Sim.VMainF1.next_key_pos _ _
  refine ⟨hd, ?_⟩
  have hlen : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64))).length = 8 := by
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel
  rw [nk_after_allocStack { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid 16 8 _
    (by rw [hlen]; decide), hlen]
  change ((LLVM2Lean.IR.alignTo ((next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16).toInt.toNat + 8) (8 : N).toNat : Nat) : Int) = _
  generalize next_key_with_alignment σ.state_memory_stack.Memory_stack_memory 16 = K at hd hpos ⊢
  obtain ⟨j, hj⟩ := hd
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8]
  have : K.toInt.toNat + 8 = 8 * (2 * j.toNat + 1) := by omega
  rw [this, LLVM2Lean.IR.alignTo_of_dvd (Nat.dvd_mul_right _ _)]
  omega

/-- `alloca i64`'s bytes carry no allocation ids. -/
theorem i64_bytes_noAids : ∀ mb ∈ Vellvm.Utils.ListUtil.concat_acc
    (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64)), GlueF4.mbAids mb = [] := by
  decide +kernel

/-- **A read after `alloca i64`**: a byte of the new block (id `aid`, no stored ids), or an old byte. -/
theorem read_allocS (σ : Equiv.Bridge.VState) (aid : N) (K : Z) (a : Z)
    (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (o : Option N)
    (h : read_byte_raw_mem (Equiv.Bridge.VState.allocStack σ aid K (Vellvm.Utils.ListUtil.concat_acc
      (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64)))).state_memory_stack.Memory_stack_memory a =
        some (mb, o)) :
    (o = some aid ∧ GlueF4.mbAids mb = []) ∨ read_byte_raw_mem σ.state_memory_stack.Memory_stack_memory a = some (mb, o) := by
  by_cases hin : ∃ j : Nat, j < (Vellvm.Utils.ListUtil.concat_acc
      (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64))).length ∧ a = Z.ofInt (K.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    rw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at h
    injection h with h
    injection h with h1 h2
    refine .inl ⟨h2.symm, ?_⟩
    subst h1
    exact i64_bytes_noAids _ (List.getElem_mem hj)
  · rw [Equiv.Bridge.read_allocStack_out _ _ _ _ a (fun j hj he => hin ⟨j, hj, he⟩)] at h
    exact .inr h

/-- The log entry of `%s = alloca i64, align 16` at `base`. -/
abbrev sLog (base : Z) : LogE :=
  ⟨base, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64, declAlign i64 [al16]⟩

/-- **The `%s = alloca i64, align 16` step** of the F6 machine: the new block gets allocation id
`np8 x.st`, is logged at `sLog base` with `base` Vellvm's next 16-key, and afterwards Vellvm's next
8-key is `base + 8`. -/
theorem vstep6_allocaS (q : mcfg dtyp) (F : FTab) (x : VPos) (m : List (metadata dtyp)) (c : code dtyp)
    (hxc : x.top.code = allocaS m :: c) :
    ∃ (s' : FusedS) (base : Z), VStep6 q F x ⟨{ x.top with code := c }, x.callers, s',
        fun a => if a = np8 x.st then some (sLog base) else x.log a⟩ ∧
      Maps.lookup sId (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [np8 x.st]))) ∧
      (∀ z, z ≠ sId → Maps.lookup z (locals s') = Maps.lookup z (locals x.st)) ∧
      s'.1.state_provenance = np8 x.st ∧
      (16 : Int) ∣ base.toInt ∧ (nk8 s').toInt = base.toInt + 8 ∧
      base = next_key_with_alignment x.st.1.state_memory_stack.Memory_stack_memory 16 ∧
      (∀ a mb o, read_byte_raw_mem s'.1.state_memory_stack.Memory_stack_memory a = some (mb, o) →
        (o = some (np8 x.st) ∧ GlueF4.mbAids mb = []) ∨
          read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, o)) := by
  obtain ⟨top, cs, s, log⟩ := x
  have hAl := Equiv.Whole.RunHypF3Reach.alloca_al i64 16 s.1 rfl
  obtain ⟨hd, hk⟩ := nk8_after_alloca16 s.1 (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance)
  exact ⟨_, _, vstep6_instr top _ c cs s _ log _ hxc rfl
      (Equiv.Whole.RunHypF3Reach.alloca_step F sId i64 [al16] m top.va rfl s _ _ hAl)
      ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl,
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _, fun z hz => Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hz), rfl,
    hd, hk, rfl, fun a mb o h => read_allocS _ _ _ a mb o h⟩

end Equiv.Whole.AALinksF0FreeReloc

/-! ## Step 6: the reached walk to the zero-address `free` -/

namespace Equiv.Whole.AALinksF0FreeReloc
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 p2i)
open Equiv.Whole.AARelocSinkF6 (ptrT zId freeI headFree_freeI)
open Equiv.Whole.AALinksF0FreeReached (mId miId nId i64 subN gepZn p2i_val_step subN_op gepZn_step signed_neg
  entry_kb_at)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

theorem logG_zr (x : VPos) (aid : N) : GlueF4.logG (lower zrP) x aid = x.log aid := by
  have hgl : (lower zrP).m_globals = [] := by rw [lower_zr]; exact zr_facts.2.1
  simp [GlueF4.logG, GlueF4.globalLogE, hgl]

theorem lowBound_zr : Equiv.Ops.MemInvInitF4.lowBound (lower zrP) < 2 ^ 20 := by
  rw [lower_zr]; decide +kernel

theorem zr_ids_ne : sId ≠ rId ∧ sId ≠ mId ∧ sId ≠ miId ∧ sId ≠ nId ∧ sId ≠ zId ∧ rId ≠ mId ∧ rId ≠ miId ∧
    rId ≠ nId ∧ rId ≠ zId ∧ mId ≠ miId ∧ mId ≠ nId ∧ mId ≠ zId ∧ miId ≠ nId ∧ miId ≠ zId ∧ nId ≠ zId := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The entry facts of `zw_gep_malloc_reloc.ll` at any entry `e`: the code, `AidBound`, empty log
and locals, and Vellvm's next 16-aligned key in `(0, 2^62)`. -/
theorem zr_entry {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 zrP e) :
    ∃ mA m1 m2 mP mN mG mF c, e.2.2.2.2.top.code =
      allocaS mA :: mallocI8 rId m1 :: mallocI8 mId m2 :: p2i miId mId mP :: subN mN :: gepZn mG ::
        freeI 0 zId mF :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧ Equiv.Ops.MainEntryF4.AidBound e.2.2.2.2.st.1 ∧
    (∀ aid, e.2.2.2.2.log aid = none) ∧ (∀ y, Maps.lookup y (locals e.2.2.2.2.st) = none) ∧
    (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      e.2.2.2.2.st.1.state_memory_stack.Memory_stack_memory 16).toInt < 2 ^ 62 := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := zr_facts
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, c, hcode, hm1, hm2⟩ := zr_code
  have hba : mcfg_block_addresses (lower zrP) = [] := by rw [lower_zr]; decide +kernel
  have hni : ∀ d ∈ (lower zrP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_zr]; decide +kernel
  have hal : ∀ g ∈ (lower zrP).m_globals, g.g_alias = false := by rw [lower_zr, hgl]; decide
  have hv : ∀ g ∈ (lower zrP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [lower_zr, hgl]; decide
  have hmain : zrDf ∈ (lower zrP).m_definitions := by rw [lower_zr, hdf]; exact List.mem_singleton_self _
  have hn : dc_name (df_prototype zrDf) = Name (string.ofString "main") := by
    rw [Equiv.Sim.VMainF1.main_str]; unfold zrDf zrV; rfl
  obtain ⟨hx, hAB, hlog, hloc⟩ := LogClosedAtExamples.entry_abE_at zrP zrM zrDf zrB0 modF4_zr hba hni hal hv
    (F6.nodup_of_inF6 inF6_zr) hmain hn hargs hfind he
  have hK := entry_kb_at zrP zrM zrDf zrB0 modF4_zr hba hni hal hv (F6.nodup_of_inF6 inF6_zr) hmain hn
    hargs hfind he
  have hb := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 16
  have hlb := lowBound_zr
  refine ⟨mA, m1, m2, mP, mN, mG, mF, c, by rw [hx, hcode], hm1, hm2, hAB, hlog, hloc, ?_⟩
  have h16 : (16 : N).toNat = 16 := rfl
  have := hb.2
  rw [h16] at this
  show (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV e.2.2.2.2.st.1) 16).toInt < _
  omega

theorem np_gt (n : N) : n.toNat < (Vellvm.Semantics.Interfaces.Provenance.next_provenance n).toNat :=
  Equiv.Ops.next_provenance_toNat_gt _

set_option maxRecDepth 100000 in
/-- **The reached zero-address `free` with a non-empty `relocR`, per entry** (instance): from any
entry `e` of `zw_gep_malloc_reloc.ll`, Vellvm's run reaches `call void @free(ptr %z)` at table
`e.1`, with `LogClosedAt`. `%z` is `(a', some [aM])` at address `0`, where `aM` is `%m`'s block,
logged at a base `0 mod 16`. The log has exactly three entries: `%s` (`aS`), `%r` (`aR`, at a base
`8 mod 16`) and `%m`. `aR ∈ relocR zrP e.1` and `aM ∉ relocR zrP e.1`. -/
theorem zr_free0_reached_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 zrP e) : ∃ (x : VPos) (a' : Z) (aS aR aM : N) (bS bR bM : Z), Reach6 zrP e.1 x ∧
      AALogClosed.LogClosedAt (lower zrP) x ∧
      GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
      Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aM]))) ∧
      a'.toInt = 0 ∧
      (∀ aid, x.log aid = if aid = aM then some (mLog bM) else if aid = aR then some (mLog bR)
        else if aid = aS then some (sLog bS) else none) ∧
      aS ≠ aR ∧ aS ≠ aM ∧ aR ≠ aM ∧ bR.toInt % 16 = 8 ∧ bM.toInt % 16 = 0 ∧
      RelocTestAA.relocR zrP e.1 aR ∧ ¬ RelocTestAA.relocR zrP e.1 aM := by
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, c, hxc, hm1, hm2, hAB, hlog, hloc, hk16⟩ := zr_entry he
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := zr_ids_ne
  have hR0 := LogClosedAtExamples.reach6_of_entry he
  generalize e.1 = F at hR0 ⊢
  generalize e.2.2.2.2 = x0 at hR0 hxc hAB hlog hloc hk16 ⊢
  -- 1. `%s = alloca i64, align 16`
  obtain ⟨s1, base, st1, hlS, hlO, hprov, hd16, hnk, hbase, hread1⟩ := vstep6_allocaS (lower zrP) F x0 mA _ hxc
  have hbpos : 0 < base.toInt := hbase ▸ Equiv.Sim.VMainF1.next_key_pos _ _
  have hblt : base.toInt < 2 ^ 62 := hbase ▸ hk16
  let c1 : code dtyp := mallocI8 rId m1 :: mallocI8 mId m2 :: p2i miId mId mP :: subN mN :: gepZn mG ::
    freeI 0 zId mF :: c
  let x1 : VPos := ⟨{ x0.top with code := c1 }, x0.callers, s1,
    fun a => if a = np8 x0.st then some (sLog base) else x0.log a⟩
  -- 2. `%r = malloc(8)`
  have st2 := vstep6_malloc8 (lower zrP) F x1 rId m1 hm1 _ rfl
  let x2 := mallocPos x1 rId (mallocI8 mId m2 :: p2i miId mId mP :: subN mN :: gepZn mG :: freeI 0 zId mF :: c)
  -- 3. `%m = malloc(8)`
  have st3 := vstep6_malloc8 (lower zrP) F x2 mId m2 hm2 _ rfl
  let x3 := mallocPos x2 mId (p2i miId mId mP :: subN mN :: gepZn mG :: freeI 0 zId mF :: c)
  have hm3 : Maps.lookup mId (locals x3.st) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x2.st, some [np8 x2.st]))) := lookup_malloc8 _ _
  have hnk2 : (nk8 x2.st).toInt = base.toInt + 16 := by
    show (nk8 (malloc8St s1 rId)).toInt = _
    rw [nk8_after, hnk]; omega
  -- 4. `%mi = ptrtoint ptr %m to i64`
  obtain ⟨i, hi, hr4⟩ := p2i_val_step F miId mId mP x3.top.va x3.st (nk8 x2.st, some [np8 x2.st]) hm3
  let s4 := withLocals x3.st (Maps.add miId (DVALUE_Base (DVALUE_I 64 i)) (locals x3.st))
  have st4 := vstep6_instr (q := lower zrP) x3.top _ (subN mN :: gepZn mG :: freeI 0 zId mF :: c)
    x3.callers x3.st s4 x3.log x3.log rfl rfl hr4 rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ x3.top with code := subN mN :: gepZn mG :: freeI 0 zId mF :: c }, x3.callers, s4, x3.log⟩
  -- 5. `%n = sub i64 0, %mi`
  have hmi4 : Maps.lookup miId (locals x4.st) = some (DVALUE_Base (DVALUE_I 64 i)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let j := Equiv.Bridge.Int.ofBV 64 (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 0) - Equiv.Bridge.Int.toBV 64 i)
  let s5 := withLocals x4.st (Maps.add nId (DVALUE_Base (DVALUE_I 64 j)) (locals x4.st))
  have hr5 : RunsTo F (denote_instr (subN mN) x4.top.va) x4.st () s5 :=
    fun r _ k => VRun_instr_op r nId _ mN _ k _ _ (subN_op _ i hmi4)
  have st5 := vstep6_instr (q := lower zrP) x4.top _ (gepZn mG :: freeI 0 zId mF :: c)
    x4.callers x4.st s5 x4.log x4.log rfl rfl hr5 rfl ⟨rfl, rfl⟩ rfl
  let x5 : VPos := ⟨{ x4.top with code := gepZn mG :: freeI 0 zId mF :: c }, x4.callers, s5, x4.log⟩
  -- 6. `%z = getelementptr i8, ptr %m, i64 %n`
  have hm5 : Maps.lookup mId (locals x5.st) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x2.st, some [np8 x2.st]))) := by
    show Maps.lookup mId (Maps.add nId _ (Maps.add miId _ (locals x3.st))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm n11), Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm n10), hm3]
  have hn5 : Maps.lookup nId (locals x5.st) = some (DVALUE_Base (DVALUE_I 64 j)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨a', ha', hr6⟩ := gepZn_step F mG x5.top.va x5.st (nk8 x2.st) (some [np8 x2.st]) j hm5 hn5
  let s6 := withLocals x5.st (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', some [np8 x2.st]))) (locals x5.st))
  have st6 := vstep6_instr (q := lower zrP) x5.top _ (freeI 0 zId mF :: c)
    x5.callers x5.st s6 x5.log x5.log rfl rfl hr6 rfl ⟨rfl, rfl⟩ rfl
  let x6 : VPos := ⟨{ x5.top with code := freeI 0 zId mF :: c }, x5.callers, s6, x5.log⟩
  have hR1 : Reach6 zrP F x1 := Reach6.steps hR0 (.step st1 (.refl _))
  have hR2 : Reach6 zrP F x2 := Reach6.steps hR0 (.step st1 (.step st2 (.refl _)))
  have hR6 : Reach6 zrP F x6 := Reach6.steps hR0
    (.step st1 (.step st2 (.step st3 (.step st4 (.step st5 (.step st6 (.refl _)))))))
  -- the address: `nk8 - unsigned i = 0`
  have hu : (Integers.unsigned 64 i).toInt = (nk8 x2.st).toInt := by
    have h := hi
    change (Integers.unsigned 64 i).toInt = (nk8 x2.st).toInt % 2 ^ 64 at h
    rw [h]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ha0 : a'.toInt = 0 := by
    rw [ha', signed_neg i (by omega) (by omega), hu]; omega
  -- the ids
  have hSR : (np8 x0.st).toNat < (np8 s1).toNat := by
    show _ < (Vellvm.Semantics.Interfaces.Provenance.next_provenance s1.1.state_provenance).toNat
    rw [hprov]; exact np_gt _
  have hRM : (np8 s1).toNat < (np8 x2.st).toNat := np_gt _
  have h0S : x0.st.1.state_provenance.toNat < (np8 x0.st).toNat := np_gt _
  -- the log
  have hlog6 : ∀ aid, x6.log aid = if aid = np8 x2.st then some (mLog (nk8 x2.st))
      else if aid = np8 s1 then some (mLog (nk8 s1)) else if aid = np8 x0.st then some (sLog base) else none := by
    intro aid; show (if _ = _ then _ else if _ = _ then _ else if _ = _ then _ else _) = _; rw [hlog]
  -- the locals carry only the three ids
  have hloc6 : ∀ y v, Maps.lookup y (locals x6.st) = some v → ∀ aid ∈ RelF3.dvAids v,
      aid = np8 x2.st ∨ aid = np8 s1 ∨ aid = np8 x0.st := by
    intro y v hv aid ha
    change Maps.lookup y (Maps.add zId _ (Maps.add nId _ (Maps.add miId _ (Maps.add mId _
      (Maps.add rId _ (locals s1)))))) = _ at hv
    have hp : ∀ (a : Z) (o : N), v = DVALUE_Base (DVALUE_Pointer (a, some [o])) → aid = o := by
      rintro a o rfl; simpa [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] using ha
    have hI : ∀ (k : Integers.bit_int 64), v ≠ DVALUE_Base (DVALUE_I 64 k) := by
      rintro k rfl; simp [RelF3.dvAids] at ha
    by_cases hz : y = zId
    · subst hz; rw [Equiv.Sim.RMLaw.lookup_add_eq] at hv; exact .inl (hp _ _ (Option.some.inj hv).symm)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hz)] at hv
    by_cases hn : y = nId
    · subst hn; rw [Equiv.Sim.RMLaw.lookup_add_eq] at hv; exact absurd (Option.some.inj hv).symm (hI _)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hn)] at hv
    by_cases hmi : y = miId
    · subst hmi; rw [Equiv.Sim.RMLaw.lookup_add_eq] at hv; exact absurd (Option.some.inj hv).symm (hI _)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hmi)] at hv
    by_cases hm : y = mId
    · subst hm; rw [Equiv.Sim.RMLaw.lookup_add_eq] at hv; exact .inl (hp _ _ (Option.some.inj hv).symm)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hm)] at hv
    by_cases hr : y = rId
    · subst hr; rw [Equiv.Sim.RMLaw.lookup_add_eq] at hv; exact .inr (.inl (hp _ _ (Option.some.inj hv).symm))
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hr)] at hv
    by_cases hs : y = sId
    · subst hs; rw [hlS] at hv; exact .inr (.inr (hp _ _ (Option.some.inj hv).symm))
    rw [hlO y hs, hloc] at hv; cases hv
  have neRM : np8 s1 ≠ np8 x2.st := fun h => by rw [h] at hRM; omega
  have neSM : np8 x0.st ≠ np8 x2.st := fun h => by rw [h] at hSR; omega
  have neSR : np8 x0.st ≠ np8 s1 := fun h => by rw [h] at hSR; omega
  have hLC : AALogClosed.LogClosedAt (lower zrP) x6 := by
    refine AALogClosed.logClosedAt_of_pair (ex := none) rfl (fun _ h => by cases h) ⟨?_, ?_⟩
    · intro y v hv _ aid ha
      rw [logG_zr, hlog6]
      rcases hloc6 y v hv aid ha with h | h | h <;> subst h <;> simp [neRM, neSM, neSR]
    · intro a mb aid0 hr hl aid ha
      rw [logG_zr, hlog6] at hl
      change read_byte_raw_mem (malloc8St (malloc8St s1 rId) mId).1.state_memory_stack.Memory_stack_memory a = _ at hr
      rcases LogClosedAtExamples.read_malloc8 _ mId a mb (some aid0) hr with ⟨-, hm⟩ | hr
      · rw [hm] at ha; cases ha
      rcases LogClosedAtExamples.read_malloc8 _ rId a mb (some aid0) hr with ⟨-, hm⟩ | hr
      · rw [hm] at ha; cases ha
      rcases hread1 a mb (some aid0) hr with ⟨-, hm⟩ | hr
      · rw [hm] at ha; cases ha
      exfalso
      have hb := hAB a mb aid0 hr
      have e1 : aid0 ≠ np8 x2.st := fun h => by subst h; omega
      have e2 : aid0 ≠ np8 s1 := fun h => by subst h; omega
      have e3 : aid0 ≠ np8 x0.st := fun h => by subst h; omega
      simp [e1, e2, e3] at hl
  -- the `relocR` links at the two `malloc` heads
  have hT1 := RelocTestAA.relocTest_relocR inF6_zr (F := F) x1 hR1
    (RelocTestAA.Examples.headMalloc_mallocI8 (y := x1) rfl)
  have hT2 := RelocTestAA.relocTest_relocR inF6_zr (F := F) x2 hR2
    (RelocTestAA.Examples.headMalloc_mallocI8 (y := x2) rfl)
  have h1 : (nk8 s1).toInt % 16 = 8 := by rw [hnk]; omega
  have h2 : (nk8 x2.st).toInt % 16 = 0 := by rw [hnk2]; omega
  refine ⟨x6, a', np8 x0.st, np8 s1, np8 x2.st, base, nk8 s1, nk8 x2.st, hR6, hLC,
    headFree_freeI x6 0 zId mF c rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ha0, hlog6,
    neSR, neSM, neRM, h1, h2, hT1.2 h1, fun h => ?_⟩
  have h8 : (nk8 x2.st).toInt % 16 = 8 := hT2.1 h
  omega

/-- `zw_gep_malloc_reloc.ll`'s run has an entry. -/
theorem zr_entry_ex : ∃ e, Entry6 zrP e := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := zr_facts
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry zrP zrM zrDf zrB0 modF4_zr
    (by rw [lower_zr]; decide +kernel) (by rw [lower_zr]; decide +kernel)
    (by rw [lower_zr, hgl]; decide) (by rw [lower_zr, hgl]; decide)
    (by rw [lower_zr, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold zrDf zrV; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-- **Instance at `F0`, with `relocR zrP (F0 zrP)` non-empty**: `zr_free0_reached_at` at the chosen
entry, whose table is `F6EntryF0.F0 zrP`. A reached zero-address `free` head with `LogClosedAt`,
freeing `%m`'s block `aM` (not in `relocR`), while `%r`'s block `aR` is in `relocR`, logged at a base
`8 mod 16`. -/
theorem zr_free0_reached_F0 : ∃ (x : VPos) (a' : Z) (aR aM : N) (bR bM : Z),
    Reach6 zrP (F6EntryF0.F0 zrP) x ∧ AALogClosed.LogClosedAt (lower zrP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aM]))) ∧
    a'.toInt = 0 ∧ x.log aM = some (mLog bM) ∧ x.log aR = some (mLog bR) ∧ aR ≠ aM ∧
    bR.toInt % 16 = 8 ∧ bM.toInt % 16 = 0 ∧
    RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aR ∧ ¬ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aM := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec zr_entry_ex
  rw [← hF]
  obtain ⟨x, a', aS, aR, aM, bS, bR, bM, hR, hLC, hhf, hz, ha0, hlog, hSR, hSM, hRM, h8, h0, hrR, hrM⟩ :=
    zr_free0_reached_at he
  refine ⟨x, a', aR, aM, bR, bM, hR, hLC, hhf, hz, ha0, by rw [hlog]; simp, ?_, hRM, h8, h0, hrR, hrM⟩
  rw [hlog]; simp [hRM]

/-- **`hZR_F0_bad` applied at the reached head with `relocR` non-empty** (`AALinksF0Free`): under
`RunHypF6AA zrP`, at the zero-address `free` of `zr_free0_reached_F0`, if `Bad6AA` does not excuse
the head, the freed block is not in `relocR zrP (F0 zrP)`. Here that conclusion is also proved
directly (`¬ relocR … aM`), while `relocR … aR` holds: the leaf separates the two `malloc` blocks. -/
theorem zr_free0_hZR_F0 (hr : F6FullAA.RunHypF6AA zrP) : ∃ (x : VPos) (a' : Z) (aR aM : N),
    Reach6 zrP (F6EntryF0.F0 zrP) x ∧ AALogClosed.LogClosedAt (lower zrP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aM]))) ∧
    a'.toInt = 0 ∧ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aR ∧
    (¬ AAStmtProvisional.Bad6AA (lower zrP) (F6EntryF0.F0 zrP) x →
      ¬ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aM) := by
  obtain ⟨x, a', aR, aM, bR, bM, hR, hLC, hhf, hz, ha0, -, -, -, -, -, hrR, -⟩ := zr_free0_reached_F0
  exact ⟨x, a', aR, aM, hR, hLC, hhf, hz, ha0, hrR,
    fun hB => AALinksF0Free.hZR_F0_bad inF6_zr hr x ptrT zId a' aM hR hLC hB hhf hz ha0⟩

/-- **Reached mutation, with `relocR` non-empty**: at the head of `zr_free0_reached_F0`, the
`FreeZeroOk` leaf at `R := relocR zrP (F0 zrP)` does not fire on the freed block (it is not in
`relocR`), but at `R := relocR ∪ {aM}`, i.e. an `R` that also claims the freed `%m` block (the one
whose link to `RelocAid` fails, base `0 mod 16`), `FreeZeroOk` fails for every `Bx` not excusing the
head. -/
theorem zr_free0_not_freeZeroOk : ∃ (x : VPos) (aR aM : N),
    Reach6 zrP (F6EntryF0.F0 zrP) x ∧ GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aR ∧ ¬ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aM ∧
    (∀ Bx : VPos → Prop, ¬ Bx x → ¬ FreeSiteF6.FreeZeroOk zrP (F6EntryF0.F0 zrP)
      (fun a => RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) a ∨ a = aM) Bx) := by
  obtain ⟨x, a', aR, aM, bR, bM, hR, hLC, hhf, hz, ha0, -, -, -, -, -, hrR, hrM⟩ := zr_free0_reached_F0
  exact ⟨x, aR, aM, hR, hhf, hrR, hrM, fun Bx hB h => h x ptrT zId a' aM hR hLC hB hhf hz ha0 (.inr rfl)⟩

end Equiv.Whole.AALinksF0FreeReloc
