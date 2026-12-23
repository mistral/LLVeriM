import Equiv.Whole.F6OracleAAMalloc

/-!
# Oracle independence for `malloc`: rule 6 for `F6OracleAAMalloc` on `heap_gap.ll`

`heap_gap.ll` runs two `malloc(8)` back to back from `@main`'s entry. Vellvm places them 8 bytes
apart, so exactly one of the two heads has a Vellvm address `≡ 8 mod 16`, and the other one a
16-aligned address. Both heads are `Reach6`-reached.

* `heap_gap_heads`: both heads, the second one after one genuine `VStep6` `malloc` step.
* `heap_gap_reloc_head` / `heap_gap_aligned_head`: the reached relocated head (`nextAddr ≡ 8 mod 16`)
  and the reached 16-aligned head, with `headMalloc` and the capacity bound. These are the reusable
  positions (the relocated one is what the `AdAA R K` state builds on).
* `notBadPlaceAA_malloc8_aligned`: the 16-aligned head is not `BadPlaceAA` (the `PlaceOk` arm).
* **Instances.** `heap_gap_hok_reloc`: `mallocOk_AA_call` at the reached relocated head gives
  `RelocOk` (the `if_pos` arm). `heap_gap_hok_aligned`: at the reached 16-aligned head, it gives
  `PlaceOk` at `mallocAlignL` (the `if_neg` arm), and `rq6AA_malloc`'s placement answer is Vellvm's
  own address there.
* **Mutations.** Swapping the arms is false on each reached head: at the relocated head `PlaceOk`
  fails (`not_reloc_of_placeOk`), and at the 16-aligned head `RelocOk` fails (its residue
  conjunct). So the `if` in `hok` is decided by the head, not vacuous.
-/

namespace Equiv.Whole.F6OracleAAMalloc.Examples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Vellvm.Numeric
open Equiv.Whole.F6
open Equiv.Whole.F6OracleAA
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo nextAddr)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq RelocOk)
open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 malloc8St malloc8_step logAfter_malloc8 nk8_after
  hg_facts modF4_hg reach6_main0_entry hgDf hgB0 c8 dv8 atom_c8)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM lower_heap_gap heap_gapV)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- At a `malloc(8)` head, `nextAddr` at `mallocAlign` is `nk8`. -/
theorem nextAddr_nk8 (x : VPos) : nextAddr x.st.1 mallocAlign.toNat = (nk8 x.st).toInt := rfl

/-- The `malloc(8)` head's `headMalloc`. -/
theorem headMalloc_malloc8 {x : VPos} {i : raw_id} {mi : List (metadata dtyp)} {ci : code dtyp}
    (hc : x.top.code = mallocI8 i mi :: ci) :
    headMalloc x = some (DTYPE_Base (DTYPE_I 64), c8) := by
  simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]

set_option maxRecDepth 100000 in
/-- **Both `malloc(8)` heads of `heap_gap.ll` are reached**: `@main`'s entry `x` (first `malloc`)
and, after one `VStep6` `malloc` step, `y` (second `malloc`), with `nk8 y = nk8 x + 8`. `nk8 x` is
positive, 8-aligned and at most `lowBound + 21` with `lowBound < 2^20` (the entry's `KeysBelow`). -/
theorem heap_gap_heads : ∃ (F : FTab) (x y : VPos) (m1 m2 : List (metadata dtyp)) (c : code dtyp),
    Reach6 heap_gapP F x ∧ Reach6 heap_gapP F y ∧
    x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ y.top.code = mallocI8 qId m2 :: c ∧
    (nk8 y.st).toInt = (nk8 x.st).toInt + 8 ∧ (8 : Int) ∣ (nk8 x.st).toInt ∧
    0 < (nk8 x.st).toInt ∧ (nk8 x.st).toInt < 2 ^ 21 := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, c, hcode, hm1⟩ := hg_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have hd : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  have hnk := (Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8).2
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hnk' : (nk8 x.st).toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) + 13 : Nat) + 8 :=
    hnk
  have h0 : 0 < (nk8 x.st).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have r1 : Equiv.Whole.RunHypF3.RunsTo F _ x.st () (malloc8St x.st pId) :=
    malloc8_step F pId m1 hm1 x.top.va x.st
  have st1 : VStep6 (Equiv.Corr.lower heap_gapP) F x ⟨{ x.top with code := mallocI8 qId m2 :: c },
      x.callers, malloc8St x.st pId, _⟩ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl r1
      (logAfter_malloc8 F pId m1 x.st _ x.log (nk8 x.st) (Equiv.Whole.F6Mutations.np8 x.st)
        (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
      GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
  exact ⟨F, x, _, m1, m2, c, hR, Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _)),
    hxc, rfl, nk8_after x.st pId, hd, h0, by omega⟩

/-- **The reached relocated `malloc` head of `heap_gap.ll`** (reusable): a `Reach6` position at a
`malloc(8)` head whose Vellvm address `nextAddr _ mallocAlign` is `≡ 8 mod 16`, below
`2^47 − relocK` with its 8 bytes. -/
theorem heap_gap_reloc_head : ∃ (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp), Reach6 heap_gapP F y ∧ y.top.code = mallocI8 i mi :: ci ∧
    headMalloc y = some (DTYPE_Base (DTYPE_I 64), c8) ∧
    nextAddr y.st.1 mallocAlign.toNat % 16 = 8 ∧
    (nextAddr y.st.1 mallocAlign.toNat).toNat + 8 < 2 ^ 47 - relocK := by
  obtain ⟨F, x, y, m1, m2, c, hRx, hRy, hxc, hyc, hxy, hd, h0, hlt⟩ := heap_gap_heads
  have hk := relocK_eq
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · exact ⟨F, y, qId, m2, c, hRy, hyc, headMalloc_malloc8 hyc, by rw [nextAddr_nk8]; omega,
      by rw [nextAddr_nk8]; omega⟩
  · exact ⟨F, x, pId, m1, _, hRx, hxc, headMalloc_malloc8 hxc, by rw [nextAddr_nk8]; omega,
      by rw [nextAddr_nk8]; omega⟩

/-- **The reached 16-aligned `malloc` head of `heap_gap.ll`** (reusable): the other head, whose
Vellvm address is `≡ 0 mod 16` and below `argvLow` with its 8 bytes. -/
theorem heap_gap_aligned_head : ∃ (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp), Reach6 heap_gapP F y ∧ y.top.code = mallocI8 i mi :: ci ∧
    headMalloc y = some (DTYPE_Base (DTYPE_I 64), c8) ∧
    nextAddr y.st.1 mallocAlign.toNat % 16 = 0 ∧
    0 < nextAddr y.st.1 mallocAlign.toNat ∧
    (nextAddr y.st.1 mallocAlign.toNat).toNat + 8 < argvLow := by
  obtain ⟨F, x, y, m1, m2, c, hRx, hRy, hxc, hyc, hxy, hd, h0, hlt⟩ := heap_gap_heads
  have ha : argvLow = 2 ^ 46 := rfl
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · exact ⟨F, x, pId, m1, _, hRx, hxc, headMalloc_malloc8 hxc, by rw [nextAddr_nk8]; omega,
      by rw [nextAddr_nk8]; omega, by rw [nextAddr_nk8, ha]; omega⟩
  · exact ⟨F, y, qId, m2, c, hRy, hyc, headMalloc_malloc8 hyc, by rw [nextAddr_nk8]; omega,
      by rw [nextAddr_nk8]; omega, by rw [nextAddr_nk8, ha]; omega⟩

/-- The size `mallocOk_AA_call` reads at `malloc(8)`. -/
theorem size8 : (Integers.unsigned 64 (Integers.repr 64 (Vellvm.Semantics.Attributes.denote_int_syntax
    (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))).toInt.toNat = 8 := by
  with_unfolding_all decide

/-- `heap_gap.ll`'s `malloc` name as `mallocOk_AA_call` spells it. -/
theorem malloc_str : (string% "malloc" : string) = string.ofString "malloc" := by decide +kernel

/-- `mallocOk_AA_call` at a `malloc(8)` head, with the size read as `8`. -/
theorem mallocOk_AA_malloc8 {F : FTab} {x : VPos} (hB : ¬ BadPlaceAA F x) {i : raw_id}
    {mi : List (metadata dtyp)} {ci : code dtyp} (hyc : x.top.code = mallocI8 i mi :: ci) :
    if nextAddr x.st.1 mallocAlign.toNat % 16 = 8 then
      RelocOk x.st.1 8 (nextAddr x.st.1 mallocAlign.toNat)
    else PlaceOk x.st.1 8 mallocAlignL (nextAddr x.st.1 mallocAlign.toNat) := by
  have h := mallocOk_AA_call (y := i) (dt := DTYPE_Base DTYPE_Pointer) (sz := 64)
    (nn := Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)) (pa := []) (anns := []) (md := mi) (c := ci)
    hB (by rw [hyc]; simp only [mallocI8, Equiv.Whole.F6Mutations.mallocE, malloc_str])
  rw [size8] at h
  exact h

/-- **A reached 16-aligned `malloc(8)` below `argvLow` is not `BadPlaceAA`**: the `PlaceOk` arm.
Its 8 bytes are above every Vellvm key (`lt_next_key`); the address is nonnull, 16-aligned and fits
below `Mem.layout`'s top. -/
theorem notBadPlaceAA_malloc8_aligned (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp) (hyc : y.top.code = mallocI8 i mi :: ci) (h16 : (nk8 y.st).toInt % 16 = 0)
    (hlow : (nk8 y.st).toInt.toNat + 8 < argvLow) : ¬ BadPlaceAA F y := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hif⟩)
  · rw [hyc] at hc; simp at hc
  · rw [headMalloc_malloc8 hyc] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hev8 : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c8 y.st dv8 :=
      fun r _ k => Equiv.Sim.VInstr.VRun_atom r _ _ k _ _ (atom_c8 _)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev8
    have hvb' : vb = DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))) := by
      simp only [dv8, dvalue_to_dvalue_base] at hvb
      cases hvb; rfl
    subst hvb'
    rw [nextAddr_nk8, if_neg (by omega)] at hif
    have hn : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax
          (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))).toNat = 8 := by
      with_unfolding_all decide
    rw [hn] at hif
    have h0 : 0 < (nk8 y.st).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
    have ha : argvLow = 2 ^ 46 := rfl
    refine hif ⟨Int.le_of_lt h0, ⟨by omega, ?_, ?_⟩, fun j _ hl => ?_, hlow, by omega⟩
    · rw [mallocAlignL_eq]; omega
    · rw [layout_top]; omega
    · have hk : read_byte_raw_mem (Equiv.Ops.memV y.st.1) (Z.ofInt ((nk8 y.st).toInt + j)) ≠ none := by
        intro hn; unfold VLiveAt vmem at hl; rw [hn] at hl; exact absurd hl (by simp)
      have h1 : (Z.ofInt ((nk8 y.st).toInt + j)).toInt < (nk8 y.st).toInt :=
        Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV y.st.1) 8 _ hk
      rw [Z.toInt_ofInt] at h1
      omega

/-- **Instance (rule 6), relocated arm**: at the reached relocated `malloc(8)` head of
`heap_gap.ll`, `¬ BadPlaceAA` holds (`notBadPlaceAA_malloc8`) and `mallocOk_AA_call` gives
`RelocOk` for its 8 bytes; `Rq6AA`'s placement there is `mallocAnsAA` of Vellvm's address. -/
theorem heap_gap_hok_reloc : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧ ¬ BadPlaceAA F y ∧
    nextAddr y.st.1 mallocAlign.toNat % 16 = 8 ∧
    RelocOk y.st.1 8 (nextAddr y.st.1 mallocAlign.toNat) ∧
    Rq6AA y = [.base .free, .place (mallocAnsAA (nextAddr y.st.1 mallocAlign.toNat))] := by
  obtain ⟨F, y, i, mi, ci, hR, hyc, hm, hrel, hcap⟩ := heap_gap_reloc_head
  rw [nextAddr_nk8] at hrel hcap
  have hB := notBadPlaceAA_malloc8 F y i mi ci hyc hrel hcap
  have h := mallocOk_AA_malloc8 hB hyc
  rw [nextAddr_nk8, if_pos hrel] at h
  refine ⟨F, y, hR, hB, hrel, h, rq6AA_malloc (by rw [hm]; rfl)⟩

/-- **Instance (rule 6), 16-aligned arm**: at the reached 16-aligned `malloc(8)` head of
`heap_gap.ll`, `¬ BadPlaceAA` holds (`notBadPlaceAA_malloc8_aligned`) and `mallocOk_AA_call` gives
`PlaceOk` at `mallocAlignL`; `Rq6AA`'s placement there is Vellvm's own address, as `Rq6`'s. -/
theorem heap_gap_hok_aligned : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧ ¬ BadPlaceAA F y ∧
    nextAddr y.st.1 mallocAlign.toNat % 16 = 0 ∧
    PlaceOk y.st.1 8 mallocAlignL (nextAddr y.st.1 mallocAlign.toNat) ∧
    Rq6AA y = [.base .free, .place (nextAddr y.st.1 mallocAlign.toNat).toNat] ∧ Rq6AA y = Rq6 y := by
  obtain ⟨F, y, i, mi, ci, hR, hyc, hm, h16, -, hlow⟩ := heap_gap_aligned_head
  rw [nextAddr_nk8] at h16 hlow
  have hB := notBadPlaceAA_malloc8_aligned F y i mi ci hyc h16 hlow
  have h := mallocOk_AA_malloc8 hB hyc
  have hne : ¬ (nk8 y.st).toInt % 16 = 8 := by omega
  rw [nextAddr_nk8, if_neg hne] at h
  have hrq := rq6AA_malloc (x := y) (by rw [hm]; rfl)
  have hans : mallocAnsAA (nextAddr y.st.1 mallocAlign.toNat) = (nextAddr y.st.1 mallocAlign.toNat).toNat := by
    unfold mallocAnsAA; rw [nextAddr_nk8, if_neg hne]
  refine ⟨F, y, hR, hB, by rw [nextAddr_nk8]; exact h16, by rw [nextAddr_nk8]; exact h, by rw [hrq, hans],
    rq6AA_eq_rq6 (by rw [nextAddr_nk8]; exact hne)⟩

/-- **Mutation, relocated arm**: at the reached relocated head, the other arm (`PlaceOk` at
`mallocAlignL`) is false, so `hok`'s `if_pos` is needed there. -/
theorem mut_reloc_not_placeOk : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧
    ¬ PlaceOk y.st.1 8 mallocAlignL (nextAddr y.st.1 mallocAlign.toNat) := by
  obtain ⟨F, y, -, -, -, hR, -, -, hrel, -⟩ := heap_gap_reloc_head
  exact ⟨F, y, hR, fun h => not_reloc_of_placeOk h hrel⟩

/-- **Mutation, 16-aligned arm**: at the reached 16-aligned head, the other arm (`RelocOk`) is
false, so `hok`'s `if_neg` is needed there. -/
theorem mut_aligned_not_relocOk : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧
    ¬ RelocOk y.st.1 8 (nextAddr y.st.1 mallocAlign.toNat) := by
  obtain ⟨F, y, -, -, -, hR, -, -, h16, -⟩ := heap_gap_aligned_head
  exact ⟨F, y, hR, fun h => by have := h.2.1; omega⟩

end Equiv.Whole.F6OracleAAMalloc.Examples
