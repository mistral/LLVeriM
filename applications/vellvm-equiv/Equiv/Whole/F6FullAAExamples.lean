import Equiv.Whole.F6FullAA
import Equiv.Whole.AASinkExamples
import Equiv.Whole.GlueF6FullRet1
import Equiv.Differences.Vellvm.D0039

/-!
# Rule 6 for `RunHypF6AA` and `NoRelocObs`

- `runHypF6AA_ret1` (instance): `RunHypF6AA ret1P`. `ret1.ll`'s reached positions have empty code
  (`GlueF6FullRet1.reach_r1_tpl`), so no arm of the sink applies, and `runHypF6AA_of` lifts
  `GlueF6FullRet1.runHypF6_ret1`.
- `heap_gap_reach_relocObs` (mutation of `NoRelocObs`): on Vellvm's run of `heap_gap.ll`, one of the
  two `malloc(8)` blocks is placed at a base `8 mod 16`, so it is a `RelocAid`, and its `ptrtoint`
  is reached and is the sink `BadAddrObsAA`. So `¬ NoRelocObs heap_gapP`.
- `heap_gap_reach_noRelocObs` (control): the `ptrtoint` of the other, 16-aligned block is reached
  and is not the sink.
- `heap_low4_reach_relocObs` (mutation, D-0039's second observing program, `ptrtoint %q & 15`):
  `ptrtoint ptr %q` is reached, and it is the sink `BadAddrObsAA` once `%q`'s logged base is
  `8 mod 16`. The base is left existential, as in `AASinkExamples.heap_low4_reach_addrObs`; on the
  concrete run it is `56` (Vellvm `p` at 48, `q` at 56, NoRelocObs fails at Head (ptrtoint %q)).
- `not_inF6_D0039` (D-0039's UB half): `D-0039.ll` is outside `InF6`, because `accessAnnOk` admits
  access alignments up to 8 only and its store is `align 16`. So the UB half of D-0039 is excluded
  by the fragment, not by `NoRelocObs`, and `RunHypF4At` (D-0009's `BadAlign`) is unchanged.

The `BadPlaceAA` side of rule 6 (a reached relocated placement, and the `RelocOk` capacity
mutation) uses `F6OracleAA`'s proofs (`heap_gap_reloc_reach`). All proofs use the three standard
axioms.
-/

namespace Equiv.Whole.F6FullAAExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Instance: `ret1.ll` -/

/-- **`NoRelocObs` on `ret1.ll`**: every reached position has empty code, so no arm applies. -/
theorem noRelocObs_ret1 : NoRelocObs Equiv.Whole.ExamplesRunF1.ret1P := by
  intro F x hR hB
  obtain ⟨-, -, b, hb, k, -, hcode, -⟩ := GlueF6FullRet1.reach_r1_tpl F x hR
  have hb : b ∈ [GlueF6FullRet1.r1B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  have hc : x.top.code = [] := by rw [hcode, GlueF6FullRet1.r1_facts.2.1]; exact List.drop_nil
  rcases hB with ⟨o, -, -, -, ho, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ | ⟨_, _, _, _, hh, -⟩
  · simp [headAddrObs, hc] at ho
  · simp [headAccess, hc] at hh
  · rw [hc] at hh; cases hh
  · simp [GlueF4.headFree, hc] at hh

/-- **Instance** of rule 6: `RunHypF6AA` holds on `ret1.ll`. -/
theorem runHypF6AA_ret1 : RunHypF6AA Equiv.Whole.ExamplesRunF1.ret1P :=
  runHypF6AA_of GlueF6FullRet1.runHypF6_ret1 noRelocObs_ret1

/-! ## Mutation and control: `heap_gap.ll` -/

/-- A `ptrtoint` head is not `icmp e, e`. -/
theorem p2i_not_icmpSelf (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = p2i d y m :: c) : ¬ IcmpSelf x :=
  not_headICmpSelf_of_code hc (by intros; simp)

/-- A `malloc(8)` block logged at a base `8 mod 16` is a relocated allocation. -/
theorem relocAid_mLog (x : VPos) (aid : N) (base : Z) (hl : x.log aid = some (mLog base))
    (h8 : (8 : Int) ∣ base.toInt) (h16 : ¬ (16 : Int) ∣ base.toInt) : RelocAid x aid :=
  ⟨mLog base, hl, rfl, by show base.toInt % 16 = 8; omega⟩

/-- **A `ptrtoint` of a relocated allocation is the sink `BadAddrObsAA`.** -/
theorem p2i_relocObs (F : FTab) (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = p2i d y m :: c) (a : Z) (aid : N)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hS : RelocAid x aid) : BadAddrObsAA (RelocAid x) F x :=
  p2i_addrObs (S := RelocAid x) F x d y m c hc a aid hy hS

set_option maxRecDepth 100000 in
/-- **Mutation** of `NoRelocObs` (D-0039's heap arm, relocated): on Vellvm's run of `heap_gap.ll`,
the two `malloc(8)` blocks are 8 bytes apart (`nk8_after`), so one has a base `8 mod 16` and is a
`RelocAid`. Its `ptrtoint` is reached and is `BadAddrObsAA`. -/
theorem heap_gap_reach_relocObs : ∃ F x, Reach6 heap_gapP F x ∧ BadAddrObsAA (RelocAid x) F x := by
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
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR2 : Reach6 heap_gapP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · -- `%q`'s base is `nk8 + 8`, which is `8 mod 16`.
    obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    refine ⟨F, _, Reach6.steps hR2 (.step st3 (.refl _)), p2i_relocObs F _ bId qId m4 c rfl
      (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId)) ?_
      (relocAid_mLog _ _ (nk8 (malloc8St x.st pId)) ?_ ?_ ?_)⟩
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · rw [nk8_after]; omega
    · rw [nk8_after]; omega
  · refine ⟨F, x2, hR2, p2i_relocObs F x2 aId pId m3 _ rfl _ _ hp2
      (relocAid_mLog _ _ (nk8 x.st) ?_ hd h16)⟩
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]

/-- **`NoRelocObs` fails on `heap_gap.ll`.** -/
theorem not_noRelocObs_heap_gap : ¬ NoRelocObs heap_gapP := fun h =>
  let ⟨F, x, hR, hB⟩ := heap_gap_reach_relocObs
  h F x hR hB

/-- **Control**: on Vellvm's run of `heap_gap.ll`, the `ptrtoint` of the 16-aligned `malloc(8)`
block is reached and is not the sink `BadAddrObsAA` (a `RelocAid` is a `Mis16Aid`). -/
theorem heap_gap_reach_noRelocObs : ∃ F x, Reach6 heap_gapP F x ∧
    (∃ d y m c, x.top.code = p2i d y m :: c) ∧ ¬ BadAddrObsAA (RelocAid x) F x := by
  obtain ⟨F, x, hR, hc, hn⟩ := heap_gap_reach_noAddrObs
  exact ⟨F, x, hR, hc, fun hB =>
    hn (badAddrObs_mono (fun _ => relocAid_mis16) (badAddrObs_of_AA hB))⟩

/-! ## Mutation: `heap_low4.ll` -/

/-- **Mutation** of `NoRelocObs` on `heap_low4.ll` (`ptrtoint %q & 15`: Vellvm 8, LLVM2Lean 0):
`ptrtoint ptr %q` is reached, reads the address of `%q`'s `malloc(8)` block (logged as `mLog base`),
and is the sink `BadAddrObsAA (RelocAid x)` whenever `base` is `8 mod 16`, which it is on the
concrete run (`56`). -/
theorem heap_low4_reach_relocObs : ∃ F x aid base, Reach6 heap_low4P F x ∧
    x.log aid = some (mLog base) ∧ (base.toInt % 16 = 8 → BadAddrObsAA (RelocAid x) F x) := by
  obtain ⟨F, x, aid, hR, ⟨base, hl⟩, h⟩ := heap_low4_reach_addrObs
  exact ⟨F, x, aid, base, hR, hl, fun h8 => h _ ⟨mLog base, hl, rfl, h8⟩⟩

/-- **`NoRelocObs` fails on `heap_low4.ll`** once `%q`'s reached base is `8 mod 16`. -/
theorem not_noRelocObs_heap_low4 : ∃ F x aid base, Reach6 heap_low4P F x ∧
    x.log aid = some (mLog base) ∧ (base.toInt % 16 = 8 → ¬ NoRelocObs heap_low4P) :=
  let ⟨F, x, aid, base, hR, hl, h⟩ := heap_low4_reach_relocObs
  ⟨F, x, aid, base, hR, hl, fun h8 hN => hN F x hR (h h8)⟩

/-! ## D-0039's UB half is outside the fragment -/

/-- **`D-0039.ll` is outside `InF6`** (`accessAnnOk`: its `store` is `align 16`, above 8). -/
theorem not_inF6_D0039 : ¬ Equiv.Fragment.InF6 Equiv.Differences.Vellvm.D0039.D0039 := by
  decide +kernel

end Equiv.Whole.F6FullAAExamples
