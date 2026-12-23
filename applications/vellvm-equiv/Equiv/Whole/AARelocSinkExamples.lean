import Equiv.Whole.AARelocSinkOpd
import Equiv.Whole.F6FullAAExamples

/-!
# rule 6 for `AARelocSink`

On Vellvm's run of `heap_gap.ll` (two `malloc(8)`, then the `ptrtoint` of each), the two
blocks are 8 bytes apart, so exactly one has a base `8 mod 16` and is a `RelocAid`.

- `heap_gap_ptrtoint_notReloc` (instance): at the reached `ptrtoint` of the 16-aligned block, the
  sink does not fire (`F6FullAAExamples.heap_gap_reach_noRelocObs`), and `notRelocVal_ptrtoint`
  gives `NotRelocVal (RelocAid x)` for the operand, which evaluates to a pointer with one logged
  allocation id.
- `heap_gap_ptrtoint_reloc` (mutation): at the reached `ptrtoint` of the relocated block, the
  operand's value is not `NotRelocVal (RelocAid x)`. So the projection's conclusion fails where its
  hypothesis (the sink's negation, from `NoRelocObs`) fails: `badAA_ptrtoint` there is the sink.

- `not_exemptHeadOpd_heap_gap` (mutation of the Prop `ExemptHeadOpd`) at the relocated block's
  id, given the log guard `LogClosedAt` at the reached head (its discharge there is by rule 6), and
  `exemptHeadOpd_ret1` (instance of `ExemptHeadOpd` and `RelocLinkHead`, at any set, on
  `ret1.ll`), with `exemptHeadOpd_reloc` applied to it at the non-empty `R := fun _ => True`.

The other arms' reached instances are `AARelocSinkF6.free0_q_reach_addrObs` and
`free0_ctl_free_not_addrObsFree` (arm 4), and
`AARelocSinkF6LoadPuts.mut_slot_intload_reach_iff` (arm 2). Arm 3's reached
sink is `mut_puts`. All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocSinkExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
open Equiv.Whole.AARelocSink
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- **Instance**: on Vellvm's run of `heap_gap.ll`, the `ptrtoint` of the 16-aligned `malloc(8)`
block is reached; its operand is that block's pointer (one allocation id), the sink does not fire,
and `notRelocVal_ptrtoint` gives `NotRelocVal (RelocAid x)` for the operand's value. -/
theorem heap_gap_ptrtoint_notReloc : ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
    x.top.code = p2i d y m :: c ∧
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    ¬ BadAddrObsAA (RelocAid x) F x ∧
    NotRelocVal (RelocAid x) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := by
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
  have hlp : x2.log (np8 x.st) = some (mLog (nk8 x.st)) := by
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]
  -- the projection at a reached `ptrtoint` whose sink does not fire
  have fin : ∀ x' (d y : raw_id) m c' a aid, Reach6 heap_gapP F x' → x'.top.code = p2i d y m :: c' →
      Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
      ¬ BadAddrObs (Mis16Aid x') F x' → ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
        x.top.code = p2i d y m :: c ∧
        Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
        ¬ BadAddrObsAA (RelocAid x) F x ∧
        NotRelocVal (RelocAid x) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := by
    intro x' d y m c' a aid hR' hc hy hn
    have hB : ¬ BadAddrObsAA (RelocAid x') F x' := fun hB =>
      hn (badAddrObs_mono (fun _ => relocAid_mis16) (badAddrObs_of_AA hB))
    refine ⟨F, x', d, y, m, c', a, aid, hR', hc, hy, hB, notRelocVal_ptrtoint hB (fun _ h => h) hc _ ?_⟩
    simp only [Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2]
    simpa [Equiv.Sim.VInstr.atomVal] using hy
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · exact fin x2 aId pId m3 _ _ _ hR2 rfl hp2 (p2i_not_addrObs F x2 aId pId m3 _ rfl _ _ hp2 _ hlp h16)
  · obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
    refine fin _ bId qId m4 c (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId))
      (Reach6.steps hR2 (.step st3 (.refl _))) rfl ?_
      (p2i_not_addrObs F _ bId qId m4 c rfl (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId)) ?_
        (mLog (nk8 (malloc8St x.st pId))) ?_ ?_)
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · show (16 : Int) ∣ (nk8 (malloc8St x.st pId)).toInt
      rw [nk8_after]; omega

set_option maxRecDepth 100000 in
/-- **Mutation**: on Vellvm's run of `heap_gap.ll`, the `ptrtoint` of the relocated `malloc(8)`
block (base `8 mod 16`) is reached; its operand's value is **not** `NotRelocVal (RelocAid x)`, and the
position is the sink (so `notRelocVal_ptrtoint`'s premise `hB` fails exactly there). -/
theorem heap_gap_ptrtoint_reloc : ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
    x.top.code = p2i d y m :: c ∧
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    BadAddrObsAA (RelocAid x) F x ∧
    ¬ NotRelocVal (RelocAid x) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := by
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
  have fin : ∀ x' (d y : raw_id) m c' a aid, Reach6 heap_gapP F x' → x'.top.code = p2i d y m :: c' →
      Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
      RelocAid x' aid → ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
        x.top.code = p2i d y m :: c ∧
        Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
        BadAddrObsAA (RelocAid x) F x ∧
        ¬ NotRelocVal (RelocAid x) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    fun x' d y m c' a aid hR' hc hy hS => ⟨F, x', d, y, m, c', a, aid, hR', hc, hy,
      p2i_relocObs F x' d y m c' hc a aid hy hS, fun h => h (a, some [aid]) aid rfl rfl hS⟩
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    refine fin _ bId qId m4 c (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId))
      (Reach6.steps hR2 (.step st3 (.refl _))) rfl ?_ (relocAid_mLog _ _ (nk8 (malloc8St x.st pId)) ?_ ?_ ?_)
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · rw [nk8_after]; omega
    · rw [nk8_after]; omega
  · refine fin x2 aId pId m3 _ _ _ hR2 rfl hp2 (relocAid_mLog _ _ (nk8 x.st) ?_ hd h16)
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]

/-- **Control for the icmp-self exemption**: at a reached `icmp e, e` (AASink's
`icmp_self_reach_not_addrObs`), no sink fires, so `ExemptHeadOpd` asks nothing there
(`HeadICmpSelf` is its first exclusion). -/
example {S : N → Prop} {F : FTab} {x : VPos} (hs : HeadICmpSelf x) : ¬ BadAddrObsAA S F x :=
  not_badAddrObs_of_icmpSelf hs

/-! ## Rule 6 for the Props `ExemptHeadOpd` and `RelocLinkHead` -/

/-- **Mutation** of `ExemptHeadOpd`: on `heap_gap.ll`, at the exempt set `{aid}` of the relocated
block, the reached `ptrtoint` of that block observes it, so the head premise fails wherever the log
guard `LogClosedAt` holds at that head. The guard at that position (both locals' ids and every
pointer byte of a logged block are logged: the two blocks are logged at their `malloc`s and hold
poison bytes) is proved in `LogClosedAtExamples`, and the unconditional form is
`LogClosedAtExamples.not_exemptHeadOpd_heap_gap'`. -/
theorem not_exemptHeadOpd_heap_gap : ∃ F aid x, Reach6 heap_gapP F x ∧
    (AALogClosed.LogClosedAt (Equiv.Corr.lower heap_gapP) x →
      ¬ ExemptHeadOpd (fun a => a = aid) heap_gapP F) := by
  obtain ⟨F, x, d, y, m, c, a, aid, hR, hc, hy, -, -⟩ := heap_gap_ptrtoint_reloc
  exact ⟨F, aid, x, hR, fun hLC h => h x hR hLC (p2i_not_icmpSelf x d y m c hc)
    (ptrT, EXP_Ident (ID_Local y))
    (by simp [headAddrObs, hc]) _ (fun r _ k => VRun_atom r _ _ k _ _ hy) (a, some [aid]) aid rfl rfl rfl⟩

/-- **Instance** of `ExemptHeadOpd` and `RelocLinkHead` at the full set (every id exempt, every id
in `R`): on `ret1.ll` no reached head observes an address, so both hold for any set. -/
theorem exemptHeadOpd_ret1 (E : N → Prop) (F : FTab) :
    ExemptHeadOpd E Equiv.Whole.ExamplesRunF1.ret1P F ∧
    RelocLinkHead E Equiv.Whole.ExamplesRunF1.ret1P F := by
  have hno : ∀ x, Reach6 Equiv.Whole.ExamplesRunF1.ret1P F x → headAddrObs x = [] := by
    intro x hR
    obtain ⟨-, -, b, hb, k, -, hcode, -⟩ := GlueF6FullRet1.reach_r1_tpl F x hR
    have hb : b ∈ [GlueF6FullRet1.r1B0] := hb
    rw [List.mem_singleton] at hb; subst hb
    have hc : x.top.code = [] := by rw [hcode, GlueF6FullRet1.r1_facts.2.1]; exact List.drop_nil
    simp [headAddrObs, hc]
  refine ⟨?_, ?_⟩
  · intro x hR _ _ o ho; rw [hno x hR] at ho; cases ho
  · intro x hR _ o ho; rw [hno x hR] at ho; cases ho

/-- The instance at a non-empty `R` through `exemptHeadOpd_reloc`: `NoRelocObs ret1P` and the
(vacuous) link give the head premise at `R := fun _ => True`. -/
example (F : FTab) : ExemptHeadOpd (fun _ => True) Equiv.Whole.ExamplesRunF1.ret1P F :=
  exemptHeadOpd_reloc noRelocObs_ret1 (exemptHeadOpd_ret1 _ F).2

end Equiv.Whole.AARelocSinkExamples
