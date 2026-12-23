import Equiv.Whole.AARelocLinkHeadRelocR
import Equiv.Whole.LogClosedAtExamples
import Equiv.Whole.RelocFreshEntryAAExamples
import Equiv.Whole.LogClosedAtF0

/-!
# Rule 6 for `relocLinkHead_relocR`

On Vellvm's run of `heap_gap.ll` (`%p = malloc(8)`, `%q = malloc(8)`, `%a = ptrtoint ptr %p`,
`%b = ptrtoint ptr %q`, …). Vellvm places the two blocks 8 bytes apart (`nk8_after`), so exactly one
of them has a base `8 mod 16` and is in `relocR` (its `malloc` head is reached and `RelocTest`'s
address test holds there).

- `relocLinkHead_heap_gap` (**instance, non-empty `R`**): at the reached table `F` (an entry's table)
  and the glue's set `R := relocR heap_gapP F`, the relocated block's reached `ptrtoint` head (the
  `%p` head or the `%q` head, by the first base mod 16) has `LogClosedAt`, observes a pointer whose id
  is in `relocR`, and `relocLinkHead_relocR` gives `RelocAid` there. So every premise of the link is
  met at a non-empty `R`, and its conclusion is used.
- `not_relocLinkHead_plain` (**mutation**): at the set `{aid}` of the other, 16-aligned block, the
  link fails: that block's reached `ptrtoint` head has `LogClosedAt` and observes `aid`, but its log
  entry's base is `0 mod 16`, so `RelocAid` fails. So the link is not trivially true, and
  `relocLinkHead_relocR` uses `relocR`'s address test.

- `relocLinkHead_heap_gap_F0` (**instance at the glue's own table**): the same at `F := F0 heap_gapP`
  and `R := relocR heap_gapP (F0 heap_gapP)`, through `relocLinkHead_relocR_F0` and
  `LogClosedAtExamples.heap_gap_relocHead_F0` (the relocated head reached at `F0 heap_gapP`).

All proofs use the three standard axioms.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASinkExamples Equiv.Whole.AASink Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
open Equiv.Whole.AARelocSink Equiv.Whole.LogClosedAtExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.AARelocSink.LinkHeadRelocRExamples

set_option maxRecDepth 100000 in
/-- **heap_gap.ll's entry and its code**: the reached entry position `x` (two `malloc(8)`s, then the
two `ptrtoint`s), with `AidBound`, an empty log and no locals. -/
theorem hg_entry : ∃ (F : FTab) (x : VPos) (m1 m2 m3 m4 : List (metadata dtyp)) (c : code dtyp),
    Reach6 heap_gapP F x ∧
    x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧
    Equiv.Ops.MainEntryF4.AidBound x.st.1 ∧ (∀ aid, x.log aid = none) ∧
    ∀ y, Maps.lookup y (locals x.st) = none := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, hAB, hlog, hloc⟩ := reach6_main0_entry_abE heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  exact ⟨F, x, m1, m2, m3, m4, c, hR, by rw [hx, hcode], hm1, hm2, hAB, hlog, hloc⟩

/-- **The two reached `ptrtoint` heads** of heap_gap.ll, each with `LogClosedAt`, its operand's
pointer and that block's log entry, and the two `malloc` heads (reached, with their next ids and
bases), from `hg_entry` (`hg_inLogG2` at the `%p` head, `hg_step_q` at the `%q` head). -/
theorem hg_heads : ∃ (F : FTab) (y₁ y₂ x₁ x₂ : VPos) (d₁ d₂ v₁ v₂ : raw_id)
    (m₁ m₂ : List (metadata dtyp)) (c₁ c₂ : code dtyp),
    -- the `malloc` heads
    Reach6 heap_gapP F y₁ ∧ (GlueF4.headMalloc y₁).isSome = true ∧
    Reach6 heap_gapP F y₂ ∧ (GlueF4.headMalloc y₂).isSome = true ∧
    (nk8 y₂.st).toInt = (nk8 y₁.st).toInt + 8 ∧ (8 : Int) ∣ (nk8 y₁.st).toInt ∧
    -- the `ptrtoint` heads
    Reach6 heap_gapP F x₁ ∧ x₁.top.code = p2i d₁ v₁ m₁ :: c₁ ∧
    AALogClosed.LogClosedAt (lower heap_gapP) x₁ ∧
    Maps.lookup v₁ (locals x₁.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 y₁.st, some [np8 y₁.st]))) ∧
    x₁.log (np8 y₁.st) = some (mLog (nk8 y₁.st)) ∧
    Reach6 heap_gapP F x₂ ∧ x₂.top.code = p2i d₂ v₂ m₂ :: c₂ ∧
    AALogClosed.LogClosedAt (lower heap_gapP) x₂ ∧
    Maps.lookup v₂ (locals x₂.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 y₂.st, some [np8 y₂.st]))) ∧
    x₂.log (np8 y₂.st) = some (mLog (nk8 y₂.st)) := by
  obtain ⟨F, x, m1, m2, m3, m4, c, hR, hxc, hm1, hm2, hAB, hlog, hloc⟩ := hg_entry
  have st1 := vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR1 : Reach6 heap_gapP F x1 := Reach6.steps hR (.step st1 (.refl _))
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  have hR2 := Reach6.steps hR1 (.step st2 (.refl _))
  obtain ⟨x3, hR3, hc3, hLC3, hq3, hl3⟩ := hg_step_q F x m2 m3 m4 c hR2 hAB hlog hloc
  refine ⟨F, x, x1, _, x3, aId, bId, pId, qId, m3, m4, _, c, hR,
    RelocTestAA.Examples.headMalloc_mallocI8 hxc, hR1, RelocTestAA.Examples.headMalloc_mallocI8 rfl,
    nk8_after _ _, Equiv.Whole.RunHypF3frExamples.nk_dvd8 _, hR2, rfl,
    AALogClosed.logClosedAt_of_pair rfl (fun _ h => by cases h) (hg_inLogG2 x _ _ hAB hlog hloc),
    ?_, ?_, hR3, hc3, hLC3, hq3, hl3⟩
  · show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  · show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm (np8_malloc8 _ _)))] <;> simp

/-- At a `ptrtoint ptr %v` head whose `%v` holds `(a, some [aid])`: the observed operand, its value
and the id (the premises of `RelocLinkHead` after `LogClosedAt`). -/
theorem p2i_obs (F : FTab) (x : VPos) (d v : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = p2i d v m :: c) (a : Z) (aid : N)
    (hv : Maps.lookup v (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))) :
    ∃ o ∈ headAddrObs x, EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
  ⟨(ptrT, EXP_Ident (ID_Local v)), by simp [headAddrObs, hc], fun r _ k => VRun_atom r _ _ k _ _ hv⟩

/-- **Instance (non-empty `R`)**: on heap_gap.ll, at an entry's table `F` and the glue's set
`relocR heap_gapP F`, a reached `ptrtoint` head with `LogClosedAt` observes a pointer whose id `aid`
is in `relocR heap_gapP F`, and `relocLinkHead_relocR` concludes `RelocAid x aid` there. -/
theorem relocLinkHead_heap_gap : ∃ (F : FTab) (x : VPos) (aid : N),
    (∃ e, Entry6 heap_gapP e ∧ e.1 = F) ∧ Reach6 heap_gapP F x ∧
    AALogClosed.LogClosedAt (lower heap_gapP) x ∧
    (∃ o ∈ headAddrObs x, ∃ q, EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer q)) ∧
      q.2 = some [aid]) ∧
    RelocTestAA.relocR heap_gapP F aid ∧ RelocAid x aid := by
  obtain ⟨F, y₁, y₂, x₁, x₂, d₁, d₂, v₁, v₂, m₁, m₂, c₁, c₂, hy₁, hm₁, hy₂, hm₂, h8, hd,
    hx₁, hc₁, hL₁, hv₁, -, hx₂, hc₂, hL₂, hv₂, -⟩ := hg_heads
  obtain ⟨e, he, rfl⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hx₁
  have hlink := relocLinkHead_relocR inF6_heap_gap he
  have fin : ∀ (y x : VPos) d v m c, Reach6 heap_gapP e.1 y → (GlueF4.headMalloc y).isSome = true →
      (nk8 y.st).toInt % 16 = 8 → Reach6 heap_gapP e.1 x → x.top.code = p2i d v m :: c →
      AALogClosed.LogClosedAt (lower heap_gapP) x →
      Maps.lookup v (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 y.st, some [np8 y.st]))) →
      ∃ (x : VPos) (aid : N), (∃ e', Entry6 heap_gapP e' ∧ e'.1 = e.1) ∧ Reach6 heap_gapP e.1 x ∧
        AALogClosed.LogClosedAt (lower heap_gapP) x ∧
        (∃ o ∈ headAddrObs x, ∃ q, EvalTo e.1 (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer q)) ∧
          q.2 = some [aid]) ∧
        RelocTestAA.relocR heap_gapP e.1 aid ∧ RelocAid x aid := by
    intro y x d v m c hy hm h16 hx hc hL hv
    have hr : RelocTestAA.relocR heap_gapP e.1 (np8 y.st) := ⟨y, hy, hm, rfl, h16⟩
    obtain ⟨o, ho, hev⟩ := p2i_obs e.1 x d v m c hc _ _ hv
    exact ⟨x, np8 y.st, ⟨e, he, rfl⟩, hx, hL, ⟨o, ho, _, hev, rfl⟩, hr,
      hlink x hx hL o ho _ hev _ _ rfl rfl hr⟩
  by_cases h16 : (16 : Int) ∣ (nk8 y₁.st).toInt
  · exact ⟨e.1, fin y₂ x₂ d₂ v₂ m₂ c₂ hy₂ hm₂ (by omega) hx₂ hc₂ hL₂ hv₂⟩
  · exact ⟨e.1, fin y₁ x₁ d₁ v₁ m₁ c₁ hy₁ hm₁ (by omega) hx₁ hc₁ hL₁ hv₁⟩

/-- **Mutation**: at the set `{aid}` of the 16-aligned block, the link fails. That block's reached
`ptrtoint` head has `LogClosedAt` and observes `aid`, and its log entry's base is `0 mod 16`, so
`RelocAid` fails there. -/
theorem not_relocLinkHead_plain : ∃ (F : FTab) (aid : N),
    (∃ e, Entry6 heap_gapP e ∧ e.1 = F) ∧ ¬ RelocLinkHead (fun a => a = aid) heap_gapP F := by
  obtain ⟨F, y₁, y₂, x₁, x₂, d₁, d₂, v₁, v₂, m₁, m₂, c₁, c₂, -, -, -, -, h8, hd,
    hx₁, hc₁, hL₁, hv₁, hl₁, hx₂, hc₂, hL₂, hv₂, hl₂⟩ := hg_heads
  have fin : ∀ (y x : VPos) d v m c, (16 : Int) ∣ (nk8 y.st).toInt → Reach6 heap_gapP F x →
      x.top.code = p2i d v m :: c → AALogClosed.LogClosedAt (lower heap_gapP) x →
      Maps.lookup v (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 y.st, some [np8 y.st]))) →
      x.log (np8 y.st) = some (mLog (nk8 y.st)) →
      ¬ RelocLinkHead (fun a => a = np8 y.st) heap_gapP F := by
    intro y x d v m c h16 hx hc hL hv hl h
    obtain ⟨o, ho, hev⟩ := p2i_obs F x d v m c hc _ _ hv
    obtain ⟨le, hle, -, hb⟩ := h x hx hL o ho _ hev _ _ rfl rfl rfl
    rw [hl] at hle; cases hle
    change (nk8 y.st).toInt % 16 = 8 at hb
    omega
  obtain ⟨e, he, rfl⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hx₁
  by_cases h16 : (16 : Int) ∣ (nk8 y₁.st).toInt
  · exact ⟨e.1, np8 y₁.st, ⟨e, he, rfl⟩, fin y₁ x₁ d₁ v₁ m₁ c₁ h16 hx₁ hc₁ hL₁ hv₁ hl₁⟩
  · exact ⟨e.1, np8 y₂.st, ⟨e, he, rfl⟩, fin y₂ x₂ d₂ v₂ m₂ c₂ (by omega) hx₂ hc₂ hL₂ hv₂ hl₂⟩

/-- **Instance at `F0 heap_gapP`** (the glue's table and set): a reached `ptrtoint` head with
`LogClosedAt` observes a pointer whose id is in `relocR heap_gapP (F0 heap_gapP)`, and
`relocLinkHead_relocR_F0` concludes `RelocAid x aid` there. -/
theorem relocLinkHead_heap_gap_F0 : ∃ (x : VPos) (aid : N),
    Reach6 heap_gapP (RelocTestAA.F0 heap_gapP) x ∧ AALogClosed.LogClosedAt (lower heap_gapP) x ∧
    (∃ o ∈ headAddrObs x, ∃ q, EvalTo (RelocTestAA.F0 heap_gapP) (some o.1) o.2 x.st
      (DVALUE_Base (DVALUE_Pointer q)) ∧ q.2 = some [aid]) ∧
    RelocTestAA.relocR heap_gapP (RelocTestAA.F0 heap_gapP) aid ∧ RelocAid x aid := by
  obtain ⟨x, d, v, m, c, a, aid, hx, hc, hv, hL, -, hr⟩ := LogClosedAtExamples.heap_gap_relocHead_F0
  obtain ⟨o, ho, hev⟩ := p2i_obs _ x d v m c hc a aid hv
  exact ⟨x, aid, hx, hL, ⟨o, ho, _, hev, rfl⟩, hr,
    relocLinkHead_relocR_F0 inF6_heap_gap x hx hL o ho _ hev _ _ rfl rfl hr⟩

end Equiv.Whole.AARelocSink.LinkHeadRelocRExamples
