import Equiv.Whole.AALinksF0FreeReloc
import Equiv.Whole.AAIcmpNullTplF6
import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.F6FullAAConverse
import Equiv.Whole.AAWitnessRetNoObs
import Equiv.Whole.AAWitnessRetTplSteps
import Equiv.Whole.RunHypTplF6OneBlock

/-!
# `RunHypF6AA zrP`

Proves `runHypF6AA_zr : F6FullAA.RunHypF6AA zrP`, the premise of
`AALinksF0FreeReloc.zr_free0_hZR_F0` (its steps 3-5),
so that `zr_free0_hZR_F0'` is unconditional. Program `zw_gep_malloc_reloc.ll`, one block:
`%s = alloca i64, align 16`, `%r = malloc(8)`, `%m = malloc(8)`, `%mi = ptrtoint %m`,
`%n = sub 0, %mi`, `%z = gep i8 %m, %n`, `free(%z)`, `ret 0`.

**`RunHypF6X (AddrAdmissibleAA zrP) zrP`** goes through `RunHypTplF6AA.runHypF6X_AA_of_tpl` with the
table `NJ` (Vellvm's keys below a bound at `k ≤ 2`, `nk8`'s residue mod 16 at `k = 1, 2`, then `%m`'s
pointer and log entry, `%mi`, `%n`, `%z`):
* `alloca i64, align 16` by `F6FullAAConverse.headOk_alloca_kbq`, the generic form (any `q`, the
  `BadUnnamedObs` premise as an argument), of which `a8P`'s `headOk_alloca_kb` is a corollary;
* the two `malloc(8)`s by `AAIcmpNullTplF6.headOk_malloc`: `%r` at `8 mod 16` (after the align-16
  `alloca`) passes `RelocOk`, `%m` at `0 mod 16` passes `PlaceOk`;
* the `ptrtoint ptr → i64` by `F6FullAAConverse.headOk_op` (64 bits is not wide), the `sub` and the
  flagless `gep` by `AAIcmpNullTplF6.headOk_op`;
* the `free` by `HeadOkAA.ofFree` and the named `zr_not_badFree`: `%z`'s address is `0`, and
  `GlueF4.BadFree` asks for a nonzero address.
* Initialisation: the generic `NotBadPlaceInitGen.notBadPlaceInit_tpl` (no global).

**`NoRelocObs zrP`** arm by arm (`zr_noRelocObs`). Only two heads read an address: the `ptrtoint`
of `%m` and the `free` of `%z`. Both carry `%m`'s allocation id, whose logged base is `0 mod 16`, so
it is not a `RelocAid`. `%r`, the relocated block, is never read. The `alloca`, `sub` and `gep`
heads read none, and the `malloc`/`free` callees are unbound intrinsics, so the `puts` arm never fires.

The taps' `bad_free = 1` on this program is the tap over-excluding a zero-address `free`, not a
premise failure.
`zr_not_badFree` is that reason, checked in the tree.

Rule 6: the theorem is the instance. The mutation is `not_runHypF6_zr`: with F6's `AddrAdmissible`
the program is excluded (`badPlace_malloc8` at `%r`, `8 mod 16`). The sanity instance is `zr_split`,
the kernel-checked split: at `%r`'s `malloc` Vellvm's next key is `8 mod 16` and `RelocOk` holds; at
`%m`'s it is `0 mod 16` and `PlaceOk` holds. The reloc-tap run shows
`%s` at 48, `%r` at 56 and `%m` at 64.

Dedupe: `zr_intrUnbound`/`zr_unbound`, `zr_entry0` and `zr_jump` are instances
of `RunHypTplF6OneBlock`'s generic one-block pieces, shared with `AAIcmpNullTplF6` and
`AAHeapGapRunHyp`; the quiet-head arm is `AAWitnessRetNoObs.noObs_quiet`. `noObs_p2i` and
`noObs_free0` stay here: they read `%m`'s or `%z`'s local value, which `AAWitnessRetNoObs`'s arms
(`noObs_load`/`noObs_free`, stated at `witness_ret`'s instructions) do not.
No `sorry`, no `native_decide`. Standard axioms only.
-/

namespace Equiv.Whole.AALinksF0FreeRelocRun
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.RunHypTplF6
open Equiv.Whole.AALinksF0FreeReloc
open Equiv.Whole.AASinkExamples (p2i)
open Equiv.Whole.AARelocSinkF6 (ptrT zId freeI headFree_freeI)
open Equiv.Whole.AALinksF0FreeReached (mId miId nId i64 subN gepZn p2i_val_step subN_op gepZn_step signed_neg)
open Equiv.Whole.AAIcmpNullTplF6 (TplInstrN reach6_tplN keysBelow_malloc8 headOk_malloc headOk_op)
open Equiv.Whole.RunHypTplF6AA (HeadOkAA)
open Equiv.Whole.F6FullAA (AddrAdmissibleAA RelocAid BadAddrObsAA NoRelocObs RunHypF6AA)
open Equiv.Whole.AASink (BadAddrObs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The program's block and static facts -/

set_option maxRecDepth 100000 in
theorem zr_code7 : ∃ mA m1 m2 mP mN mG mF, zrB0.blk_code =
    [allocaS mA, mallocI8 rId m1, mallocI8 mId m2, p2i miId mId mP, subN mN, gepZn mG, freeI 0 zId mF] ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, c, hc, h1, h2⟩ := zr_code
  have hl : zrB0.blk_code.length = 7 := by decide +kernel
  rw [hc] at hl
  simp only [List.length_cons] at hl
  have : c = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  exact ⟨mA, m1, m2, mP, mN, mG, mF, hc, h1, h2⟩

set_option maxRecDepth 100000 in
theorem zr_term : ∃ iid t op md, zrB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩

set_option maxRecDepth 100000 in
theorem zr_nouser : ∀ i ∈ zrB0.blk_code, isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

theorem zr_globals : (lower zrP).m_globals = [] := by rw [lower_zr]; exact zr_facts.2.1

theorem zr_hba : mcfg_block_addresses (lower zrP) = [] := by rw [lower_zr]; decide +kernel

set_option maxRecDepth 100000 in
theorem zr_hni : ∀ d ∈ (lower zrP).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  rw [lower_zr]; decide +kernel

set_option maxRecDepth 100000 in
theorem zr_decls : ∀ d ∈ (lower zrP).m_declarations,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_zr]; decide +kernel

set_option maxRecDepth 100000 in
theorem zr_decl_names : (lower zrP).m_declarations.map dc_name =
    [Name (string% "malloc"), Name (string% "free")] := by
  rw [lower_zr]; decide +kernel

theorem zr_defs : (lower zrP).m_definitions = [zrDf] := by rw [lower_zr]; exact zr_facts.1

theorem zr_main : dc_name (df_prototype zrDf) = Name (string.ofString "main") := by
  rw [Equiv.Sim.VMainF1.main_str]; unfold zrDf zrV; rfl

set_option maxRecDepth 100000 in
theorem lowBound_zr100 : Equiv.Ops.MemInvInitF4.lowBound (lower zrP) < 100 := by
  rw [lower_zr]; decide +kernel

/-- `zw_gep_malloc_reloc.ll`'s layout: its one block. -/
def zrL : Layout zrP where
  df := zrDf
  b0 := zrB0
  bs := [zrB0]
  defs := zr_defs
  find0 := zr_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact zr_nouser i hi

/-! ## `@malloc` and `@free` stay unbound -/

/-- `IntrUnbound` at every `VPre` state of `zw_gep_malloc_reloc` (`RunHypTplF6OneBlock.intrUnbound_of_static`). -/
theorem zr_intrUnbound {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower zrP) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower zrP) s0.2.2 :=
  RunHypTplF6OneBlock.intrUnbound_of_static modF4_zr zr_hba zr_hni zr_globals zr_defs zr_main hV

theorem zr_unbound {F : FTab} {x : VPos} (hR : Reach6 zrP F x) (n : raw_id)
    (hn : n ∈ [Name (string% "malloc"), Name (string% "free")]) : Maps.lookup n (globals x.st) = none :=
  RunHypTplF6OneBlock.unbound_of_decl_names (fun _ hV => zr_intrUnbound hV) zr_decls zr_decl_names hR hn

/-! ## The table -/

abbrev LBn : Nat := Equiv.Ops.MemInvInitF4.lowBound (lower zrP)

/-- `%m`'s facts: a pointer `(b, some [aid])`, `aid` logged at base `b`, `b` positive, small and
`0 mod 16`. -/
def MF (x : VPos) (b : Z) (aid : N) : Prop :=
  Maps.lookup mId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) ∧
    (∃ le : LogE, x.log aid = some le ∧ le.base = b) ∧ b.toInt % 16 = 0 ∧ 0 < b.toInt ∧ b.toInt < 2 ^ 20

/-- **The table** at index `k` of the block. -/
def NJ (_ : block dtyp) : Nat → VPos → Prop
  | 0, x => Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 13)
  | 1, x => Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 37) ∧ (nk8 x.st).toInt % 16 = 8
  | 2, x => Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 53) ∧ (nk8 x.st).toInt % 16 = 0
  | 3, x => ∃ b aid, MF x b aid
  | 4, x => ∃ b aid i, MF x b aid ∧ Maps.lookup miId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
      (Integers.unsigned 64 i).toInt = b.toInt
  | 5, x => ∃ b aid j, MF x b aid ∧ Maps.lookup nId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 j)) ∧
      (Integers.signed 64 j).toInt = -b.toInt
  | 6, x => ∃ (a' : Z) (aid : N) (le : LogE),
      Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧ a'.toInt = 0 ∧
      x.log aid = some le ∧ le.base.toInt % 16 = 0
  | _, _ => True

theorem zr_entry0 : TplEntry zrL NJ := fun _ _ _ _ _ he _ hP =>
  RunHypTplF6OneBlock.keysBelow_entry modF4_zr zr_hba zr_defs zr_facts.2.2.2 he hP

theorem hea16 : Vellvm.Semantics.Attributes.explicit_alignment [al16] = some (16 : N) := by decide +kernel
theorem szT_i64 : F6PtrMixRun.szT i64 = 8 := by decide +kernel

/-- After `%s = alloca i64, align 16`, Vellvm's next 8-key is `8 mod 16`. -/
theorem nk8_allocS (st : FusedS) : (nk8 (F6PtrMixRun.allocSt st AALinksF0FreeReloc.sId i64 16)).toInt % 16 = 8 := by
  obtain ⟨hd, hk⟩ := nk8_after_alloca16 st.1 (Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance)
  have : (nk8 (F6PtrMixRun.allocSt st AALinksF0FreeReloc.sId i64 16)).toInt =
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory 16).toInt + 8 := hk
  rw [this]; omega

theorem mf_add {x : VPos} {b : Z} {aid : N} (h : MF x b aid) (y : raw_id) (hy : y ≠ mId) (v : dvalue)
    (c : code dtyp) (va) :
    MF ⟨{ x.top with code := c, va := va }, [], withLocals x.st (Maps.add y v (locals x.st)), x.log⟩ b aid := by
  obtain ⟨hm, hl, h1, h2, h3⟩ := h
  exact ⟨by show Maps.lookup mId (Maps.add y v _) = _; rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hy]; exact hm,
    hl, h1, h2, h3⟩

set_option maxRecDepth 100000 in
theorem zr_instr : TplInstrN zrL NJ := by
  intro F b k x i c s' log' hb _ hx hd hnc hI hr hla _
  have hb : b ∈ [zrB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, hcode, -, -⟩ := zr_code7
  rw [hcode] at hd
  match k, hd, hI with
  | 0, hd, hI =>
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    have hs := F6RunHypInst.alloca_res (by decide +kernel) rfl hea16 hr
    subst hs
    refine ⟨?_, nk8_allocS x.st⟩
    have hK := F6RunHypInst.keysBelow_allocSt (by omega) (show Equiv.Ops.MemInvInitF4.KeysBelow _ (LBn + 13) from hI)
      AALinksF0FreeReloc.sId i64 16
    rw [szT_i64] at hK
    exact hK
  | 1, hd, _ => simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd; simp [isCall] at hnc
  | 2, hd, _ => simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd; simp [isCall] at hnc
  | 3, hd, hI =>
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨bm, aid, hMF⟩ := hI
    obtain ⟨i, hi, hr4⟩ := p2i_val_step F miId mId mP x.top.va x.st (bm, some [aid]) hMF.1
    have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr4).2
    subst hs
    have hla' : log' = x.log := hla
    subst hla'
    have h2 := hMF.2.2.2.1
    have h3 := hMF.2.2.2.2
    refine ⟨bm, aid, i, mf_add hMF miId (by decide +kernel) _ _ _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_⟩
    have h := hi
    change (Integers.unsigned 64 i).toInt = bm.toInt % 2 ^ 64 at h
    rw [h]; exact Int.emod_eq_of_lt (by omega) (by omega)
  | 4, hd, hI =>
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨bm, aid, i, hMF, hmi, hu⟩ := hI
    have hr5 : RunsTo F (denote_instr (subN mN) x.top.va) x.st ()
        (withLocals x.st (Maps.add nId (DVALUE_Base (DVALUE_I 64 (Equiv.Bridge.Int.ofBV 64
          (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 0) - Equiv.Bridge.Int.toBV 64 i)))) (locals x.st))) :=
      fun r _ k => VRun_instr_op r nId _ mN _ k _ _ (subN_op _ i hmi)
    have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr5).2
    subst hs
    have hla' : log' = x.log := hla
    subst hla'
    have h2 := hMF.2.2.2.1
    have h3 := hMF.2.2.2.2
    refine ⟨bm, aid, _, mf_add hMF nId (by decide +kernel) _ _ _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_⟩
    rw [signed_neg i (by omega) (by omega), hu]
  | 5, hd, hI =>
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨bm, aid, j, hMF, hn, hj⟩ := hI
    obtain ⟨a', ha', hr6⟩ := gepZn_step F mG x.top.va x.st bm (some [aid]) j hMF.1 hn
    have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr6).2
    subst hs
    have hla' : log' = x.log := hla
    subst hla'
    obtain ⟨-, ⟨le, hle, hb⟩, h1, -, -⟩ := hMF
    exact ⟨a', aid, le, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, by rw [ha', hj]; omega, hle, by rw [hb]; exact h1⟩
  | 6, hd, _ => simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd; simp [isCall] at hnc
  | k + 7, hd, _ => simp at hd

set_option maxRecDepth 100000 in
theorem zr_lib : TplLib zrL NJ := by
  intro F b k x i c n s' log' hb _ hx hd hI hn hr hla _
  have hb : b ∈ [zrB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, hcode, hm1, hm2⟩ := zr_code7
  rw [hcode] at hd
  have hlb : LBn < 100 := lowBound_zr100
  match k, hd, hI with
  | 0, hd, _ =>
    simp only [List.drop_zero, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    rw [libIntr_none_of_noCall rfl] at hn; cases hn
  | 1, hd, hI =>
    simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, -⟩ := AAWitnessRetTplSteps.wr_malloc_res hm1 hr hla
    subst hs
    obtain ⟨hK, h8⟩ := hI
    refine ⟨keysBelow_malloc8 (by omega) hK rId, ?_⟩
    rw [nk8_after]; omega
  | 2, hd, hI =>
    simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, hl⟩ := AAWitnessRetTplSteps.wr_malloc_res hm2 hr hla
    subst hs; subst hl
    obtain ⟨hK, h0⟩ := hI
    have hb := AAWitnessRetTplSteps.nk8_le (by omega) hK
    refine ⟨nk8 x.st, np8 x.st, ?_, ⟨LogE.mk (nk8 x.st) AAWitnessRetTplSteps.size8N GlueF4.mallocAlign,
      by simp, rfl⟩, h0, hb.1, by omega⟩
    show Maps.lookup mId (locals (malloc8St x.st mId)) = _
    rw [AAWitnessRetTplSteps.malloc8_locals]; simp
  | 3, hd, _ =>
    simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    rw [libIntr_none_of_noCall rfl] at hn; cases hn
  | 4, hd, _ =>
    simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    rw [libIntr_none_of_noCall rfl] at hn; cases hn
  | 5, hd, _ =>
    simp only [List.drop, List.cons.injEq] at hd; obtain ⟨rfl, -⟩ := hd
    rw [libIntr_none_of_noCall rfl] at hn; cases hn
  | 6, _, _ => trivial
  | k + 7, hd, _ => simp at hd

theorem zr_jump : TplJump zrL NJ := RunHypTplF6OneBlock.tplJump_of_ret zrL NJ rfl zr_term

/-- **Every reached position of `zw_gep_malloc_reloc.ll` satisfies the table.** -/
theorem zr_reach : ∀ F x, Reach6 zrP F x → TInv zrL NJ x :=
  reach6_tplN zrL NJ zr_entry0 zr_instr zr_lib zr_jump

/-- A reached position at index `k` of the block satisfies the table there. -/
theorem zr_at {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 zrP F x) (hk : x.top.code = zrB0.blk_code.drop k)
    (hk7 : k ≤ 7) : NJ zrB0 k x := by
  obtain ⟨-, -, b, hb, k', -, hc, hI⟩ := zr_reach F x hR
  have hb : b ∈ [zrB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  have hl := congrArg List.length (hk.symm.trans hc)
  have h7 : zrB0.blk_code.length = 7 := by obtain ⟨_, _, _, _, _, _, _, h, -⟩ := zr_code7; rw [h]; rfl
  simp only [List.length_drop, h7] at hl
  by_cases h : k' ≤ 7
  · obtain rfl : k = k' := by omega
    exact hI
  · have : k' = k' - 7 + 7 := by omega
    rw [this] at hI hc
    have : zrB0.blk_code.drop (k' - 7 + 7) = [] := List.drop_eq_nil_of_le (by omega)
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | trivial |
      (exfalso; rw [hk] at hc; rw [this] at hc; simp at hc)

/-! ## The heads -/

/-- No global of `zw_gep_malloc_reloc`, and not `@main`, is `unnamed_addr`. -/
theorem zr_unnamed {F : FTab} {x : VPos} : ¬ BadUnnamedObs (lower zrP) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [zr_globals]; decide) (by rw [lower_zr]; decide +kernel) F x

/-- **`free(%z)` is not `GlueF4.BadFree`**: `%z`'s address is `0`, and `BadFree` asks for a nonzero
one. This is why the harness's `bad_free = 1` here is an over-exclusion (README.md:68-79). -/
theorem zr_not_badFree {F : FTab} {x : VPos} {mF : List (metadata dtyp)} {c : code dtyp} {a' : Z}
    {pr : Option (List N)} (hc : x.top.code = freeI 0 zId mF :: c)
    (hz : Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', pr)))) (h0 : a'.toInt = 0) :
    ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, h1, h2, ⟨a, rfl, rfl⟩, h4, -⟩
  rw [headFree_freeI x 0 zId mF c hc] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det h2 (F6RunHypInstClauses.evalTo_local hz)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this
  exact h4 h0

set_option maxRecDepth 100000 in
/-- **`HeadOkAA` at every reached position of `zw_gep_malloc_reloc`**, from the table. -/
theorem zr_heads {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 zrP F x)
    (hk : x.top.code = zrB0.blk_code.drop k) (hI : NJ zrB0 k x) : HeadOkAA (lower zrP) F x := by
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, hcode, -, -⟩ := zr_code7
  rw [hcode] at hk
  have hUm := zr_unbound hR (Name (string% "malloc")) (by decide +kernel)
  have hUf := zr_unbound hR (Name (string% "free")) (by decide +kernel)
  have hlb : LBn < 100 := lowBound_zr100
  match k, hk, hI with
  | 0, hk, hI =>
    simp only [List.drop_zero] at hk
    exact HeadOkAA.ofHeadOk (F6FullAAConverse.headOk_alloca_kbq (t := i64) (anns := [al16]) (tl := .int 64) (al := 16) (sz := 8)
      hk rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (Or.inr rfl) (Nat.le_refl 8) (by omega) (by omega) hI zr_unnamed)
  | 1, hk, hI =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact headOk_malloc hk hUm ⟨_, by omega, by omega, hI.1⟩
  | 2, hk, hI =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact headOk_malloc hk hUm ⟨_, by omega, by omega, hI.1⟩
  | 3, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact HeadOkAA.ofHeadOk (F6FullAAConverse.headOk_op hk rfl (fun _ _ _ h => by cases h; decide) zr_unnamed)
  | 4, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact headOk_op hk (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) zr_unnamed
  | 5, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact headOk_op hk (fun _ _ _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h) zr_unnamed
  | 6, hk, hI =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    obtain ⟨a', aid, le, hz, h0, -⟩ := hI
    exact HeadOkAA.ofFree hk hUf (zr_not_badFree hk hz h0)
  | k + 7, hk, _ => exact HeadOkAA.ofHeadOk (GlueF6FullRet1.headOk_nil (by rw [hk]; simp))

/-! ## `RunHypF6X` at `AddrAdmissibleAA` -/

set_option maxRecDepth 100000 in
theorem runHypF6X_aa_zr : RunHypF6X (AddrAdmissibleAA zrP) zrP :=
  RunHypTplF6AA.runHypF6X_AA_of_tpl zrL NJ zr_reach
    (fun F x b k hR hb _ hc hI => by
      have hb : b ∈ [zrB0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact zr_heads hR hc hI)
    (NotBadPlaceInitGen.notBadPlaceInit_tpl modF4_zr zr_hba zr_hni _ zrDf rfl
      (by rw [zr_defs]; exact List.mem_singleton_self _) zr_main
      (by have := lowBound_zr100; unfold argvLow; omega)
      (NotBadPlaceInitGen.globalsSized_nil zr_globals))

/-! ## `NoRelocObs`, arm by arm -/

section Arms
variable {S : N → Prop} {F : FTab} {x : VPos}

/-- `ptrtoint ptr %m`: the read allocation is `%m`'s, logged at a base outside `S`. -/
theorem noObs_p2i {d y : raw_id} {m : List (metadata dtyp)} {c : code dtyp} {b : Z} {aid : N}
    (hc : x.top.code = p2i d y m :: c)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (b, some [aid])))) (hS : ¬ S aid) :
    ¬ BadAddrObs S F x := by
  have hO : headAddrObs x = [(ptrT, EXP_Ident (ID_Local y))] := by unfold headAddrObs; rw [hc]
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hF : GlueF4.headFree x = none := by unfold GlueF4.headFree; rw [hc]
  rintro (⟨o, v, c', aid', ho, hv, hp, hs, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
  · rw [hO, List.mem_singleton] at ho; subst ho
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hv (F6RunHypInstClauses.evalTo_local hy)] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hS hs
  · rw [hA] at h; cases h
  · rw [hc] at h; cases h
  · rw [hF] at h; cases h

/-- `free(%y)`: the freed allocation is outside `S`; the callee is an unbound intrinsic. -/
theorem noObs_free0 {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp} {a' : Z} {aid : N}
    (hc : x.top.code = freeI n y m :: c) (hU : Maps.lookup (Name (string% "free")) (globals x.st) = none)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid])))) (hS : ¬ S aid) :
    ¬ BadAddrObs S F x := by
  have hO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hF : GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local y)) := headFree_freeI x n y m c hc
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hf, _⟩ | ⟨t, e, a, aid', h, hv, -, hp, hs⟩)
  · rw [hO] at ho; cases ho
  · rw [hA] at h; cases h
  · rw [hc] at h; cases h
    exact RunHypTplF6AA.not_evalTo_global hU hf
  · rw [hF] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hv (F6RunHypInstClauses.evalTo_local hy)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hS hs

end Arms

/-- An allocation logged at a base `0 mod 16` is not a `RelocAid`. -/
theorem not_relocAid {x : VPos} {aid : N} {le : LogE} (hl : x.log aid = some le) (h0 : le.base.toInt % 16 = 0) :
    ¬ RelocAid x aid := by
  rintro ⟨le', hl', -, h8⟩
  rw [hl] at hl'; cases hl'
  omega

set_option maxRecDepth 100000 in
/-- **`NoRelocObs zrP`**: no reached head reads the address of a relocated allocation. -/
theorem zr_noRelocObs : NoRelocObs zrP := by
  intro F x hR
  obtain ⟨-, -, b, hb, k, -, hk, -⟩ := zr_reach F x hR
  have hb : b ∈ [zrB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  have hcode0 := hk
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, hcode, -, -⟩ := zr_code7
  rw [hcode] at hk
  have hUm := zr_unbound hR (Name (string% "malloc")) (by decide +kernel)
  have hUf := zr_unbound hR (Name (string% "free")) (by decide +kernel)
  show ¬ BadAddrObs _ F x
  match k, hk, hcode0 with
  | 0, hk, _ =>
    simp only [List.drop_zero] at hk
    refine AAWitnessRetNoObs.noObs_quiet (by unfold headAddrObs; rw [hk]) (RunHypF3Ctl.headAccess_none_of_alloca hk)
      (by unfold GlueF4.headFree; rw [hk]) (fun _ _ _ _ _ _ _ _ h => by rw [hk] at h; cases h)
  | 1, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact AAWitnessRetNoObs.noObs_malloc hk hUm
  | 2, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    exact AAWitnessRetNoObs.noObs_malloc hk hUm
  | 3, hk, hc0 =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    obtain ⟨bm, aid, hm, ⟨le, hl, hb⟩, h0, -⟩ := zr_at hR hc0 (by omega)
    exact noObs_p2i hk hm (not_relocAid hl (by rw [hb]; exact h0))
  | 4, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    refine AAWitnessRetNoObs.noObs_quiet (by unfold headAddrObs; rw [hk]) (by unfold headAccess; rw [hk])
      (by unfold GlueF4.headFree; rw [hk]) (fun _ _ _ _ _ _ _ _ h => by rw [hk] at h; cases h)
  | 5, hk, _ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    refine AAWitnessRetNoObs.noObs_quiet (by unfold headAddrObs; rw [hk]) (by unfold headAccess; rw [hk])
      (by unfold GlueF4.headFree; rw [hk]) (fun _ _ _ _ _ _ _ _ h => by rw [hk] at h; cases h)
  | 6, hk, hc0 =>
    simp only [List.drop_succ_cons, List.drop_zero] at hk
    obtain ⟨a', aid, le, hz, -, hl, h0⟩ := zr_at hR hc0 (by omega)
    exact noObs_free0 hk hUf hz (not_relocAid hl h0)
  | k + 7, hk, _ => exact AAWitnessRetNoObs.noObs_nil (by rw [hk]; simp)

/-! ## The theorem and its corollary -/

/-- **`RunHypF6AA zrP`**: the premise of `AALinksF0FreeReloc.zr_free0_hZR_F0`. -/
theorem runHypF6AA_zr : RunHypF6AA zrP := ⟨runHypF6X_aa_zr, zr_noRelocObs⟩

/-- **`zr_free0_hZR_F0`, unconditional.** -/
theorem zr_free0_hZR_F0' : ∃ (x : VPos) (a' : Z) (aR aM : N),
    Reach6 zrP (F6EntryF0.F0 zrP) x ∧ AALogClosed.LogClosedAt (lower zrP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aM]))) ∧
    a'.toInt = 0 ∧ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aR ∧
    (¬ AAStmtProvisional.Bad6AA (lower zrP) (F6EntryF0.F0 zrP) x →
      ¬ RelocTestAA.relocR zrP (F6EntryF0.F0 zrP) aM) :=
  zr_free0_hZR_F0 runHypF6AA_zr

/-! ## Rule 6: the mutation and the sanity instance -/

/-- A reached position at `%r`'s `malloc` with Vellvm's next 8-key at `8 mod 16`. -/
theorem zr_reach_bad : ∃ F x, Reach6 zrP F x ∧ BadPlace F x := by
  obtain ⟨e, he⟩ := zr_entry_ex
  obtain ⟨mA, m1, m2, mP, mN, mG, mF, c, hxc, -, -, -, -, -, -⟩ := zr_entry he
  obtain ⟨s1, base, st1, -, -, -, hd16, hnk, -, -⟩ := vstep6_allocaS (lower zrP) e.1 e.2.2.2.2 mA _ hxc
  refine ⟨e.1, _, Reach6.steps (LogClosedAtExamples.reach6_of_entry he) (.step st1 (.refl _)),
    badPlace_malloc8 _ _ rId m1 _ rfl ?_⟩
  show ¬ (16 : Int) ∣ (nk8 s1).toInt
  rw [hnk]; omega

/-- **Mutation** (rule 6): with F6's `AddrAdmissible` for clause 1, `zw_gep_malloc_reloc.ll` is
excluded (`%r` at `8 mod 16`). -/
theorem not_runHypF6_zr : ¬ RunHypF6 zrP := fun h =>
  let ⟨F, x, hR, hB⟩ := zr_reach_bad
  h.2.1.2 F x hR hB

set_option maxRecDepth 10000 in
/-- **Sanity instance, the split** (kernel-checked): on every reached run, at `%r`'s `malloc` Vellvm's
next 8-key is `8 mod 16` and passes `RelocOk`; at `%m`'s it is `0 mod 16` and passes `PlaceOk`. -/
theorem zr_split {F : FTab} {x : VPos} (hR : Reach6 zrP F x) :
    (x.top.code = zrB0.blk_code.drop 1 → (nk8 x.st).toInt % 16 = 8 ∧
      Equiv.Whole.RelF6.Reloc.RelocOk x.st.1 8 (nextAddr x.st.1 GlueF4.mallocAlign.toNat)) ∧
    (x.top.code = zrB0.blk_code.drop 2 → (nk8 x.st).toInt % 16 = 0 ∧
      PlaceOk x.st.1 8 mallocAlignL (nextAddr x.st.1 GlueF4.mallocAlign.toNat)) := by
  have hlb : LBn < 100 := lowBound_zr100
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨hK, h8⟩ := zr_at hR hk (by omega)
    exact ⟨h8, AAIcmpNullTplF6.relocOk_malloc8 (B := LBn + 37) (by omega) (by omega) hK h8 8 (Nat.le_refl _)⟩
  · obtain ⟨hK, h0⟩ := zr_at hR hk (by omega)
    exact ⟨h0, AAIcmpNullTplF6.placeOk_malloc8 (B := LBn + 53) (by omega) (by omega) hK (by omega) 8
      (Nat.le_refl _)⟩

end Equiv.Whole.AALinksF0FreeRelocRun
