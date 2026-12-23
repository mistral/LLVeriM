import Equiv.Whole.F6FullAAExamples

/-!
# rule 6 for the guarded `R`–`RelocAid` link

`AdAA R relocK`'s relocated set `R` is fixed along the run, while `F6FullAA.RelocAid x aid` asks for
a log entry of `aid` at `x`. A link from `R` to `RelocAid` is stated in the
**guarded** form, `R aid → (∃ le, x.log aid = some le) → RelocAid x aid`, not pointwise.

* `OtherIntrFreeAAExamples.heap_gap_entry_noRelocAid`
  and `heap_gap_pointwise_link_empty`: `heap_gap.ll`'s entry is reached with an empty log,
  so the pointwise link forces `R = ∅`.
* `heap_gap_guarded_link` (instance): on Vellvm's run of `heap_gap.ll`, after its two `malloc(8)`
  steps, one of the two blocks is a `RelocAid` (they are 8 bytes apart, `nk8_after`). At
  `R := (· = aid)`, that block's id is logged and `RelocAid` there, so the guarded link holds at
  that reached position with a nonempty `R`. The same `aid` is unlogged at the reached entry `x0`
  of the same `F`, so the pointwise link at the same `R` fails at `x0`: the guard is what makes the
  link true on this run.

The instance is at one reached position, not the guarded link at every reached position. All
proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocLinkGuardedExamples
open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- **Instance** of the guarded link at a nonempty `R`, on `heap_gap.ll`: the reached entry `x0`
and the position `x` after the two `malloc(8)` steps share `F`. Some `aid` is unlogged at `x0`
(so the pointwise link at `R := (· = aid)` fails there), and logged and `RelocAid` at `x` (so the
guarded link at that `R` holds there). -/
theorem heap_gap_guarded_link : ∃ F x0 x aid, Reach6 heap_gapP F x0 ∧ Reach6 heap_gapP F x ∧
    x0.log aid = none ∧ ¬ (∀ a, a = aid → RelocAid x0 a) ∧
    (∃ le, x.log aid = some le) ∧ RelocAid x aid ∧
    (∀ a, a = aid → (∃ le, x.log a = some le) → RelocAid x a) := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, hlog0, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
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
  have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  -- the common tail: from `x2.log aid = some (mLog base)` with `base` `8 mod 16`
  have fin : ∀ aid base, x2.log aid = some (mLog base) → (8 : Int) ∣ base.toInt →
      ¬ (16 : Int) ∣ base.toInt → ∃ F x0 x aid, Reach6 heap_gapP F x0 ∧ Reach6 heap_gapP F x ∧
        x0.log aid = none ∧ ¬ (∀ a, a = aid → RelocAid x0 a) ∧
        (∃ le, x.log aid = some le) ∧ RelocAid x aid ∧
        (∀ a, a = aid → (∃ le, x.log a = some le) → RelocAid x a) := by
    intro aid base hl h8 h16
    have hr : RelocAid x2 aid := relocAid_mLog _ _ base hl h8 h16
    refine ⟨F, x, x2, aid, hR, hR2, hlog0 aid, fun h => ?_, ⟨_, hl⟩, hr, fun a ha _ => ha ▸ hr⟩
    obtain ⟨le, hle, -⟩ := h aid rfl
    rw [hlog0 aid] at hle; cases hle
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · -- `%q`'s block, at `nk8 x.st + 8`, is the relocated one.
    refine fin (np8 x1.st) (nk8 x1.st) ?_ ?_ ?_
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · show (8:Int) ∣ (nk8 (malloc8St x.st pId)).toInt
      rw [nk8_after]; omega
    · show ¬ (16:Int) ∣ (nk8 (malloc8St x.st pId)).toInt
      rw [nk8_after]; omega
  · -- `%p`'s block, at `nk8 x.st`, is the relocated one.
    refine fin (np8 x.st) (nk8 x.st) ?_ hd h16
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]

end Equiv.Whole.AARelocLinkGuardedExamples
