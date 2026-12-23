import Equiv.Whole.RelocMappedRun
import Equiv.Whole.LdstReachedF6

/-!
# Rule 6 for `RelocMappedRun`

Reached instances on Vellvm's own runs, through `relocLogged_of_logCase` (the pointwise step of
`relocLogged_reach6`), with `logCase_of_vstep` at the `alloca` step:

* `heap_gap_relocLogged` (instance): on heap_gap.ll, after its two `malloc(8)` heads (one at an
  address `8 mod 16`, one at `0 mod 16`, `nk8_after`), `RelocLogged R` holds at `R :=` the
  relocated head's id, which is logged there.
* Mutations:
  - `heap_gap_plain_not_relocLogged`: at `R :=` the *other* head's id (base `0 mod 16`), so that
    `RelocTest` fails at that head, `RelocLogged R` fails after it.
  - `g7_alloca_not_relocLogged`: on g7_roundtrip.ll, at `R :=` the first `alloca`'s fresh id (so
    `AllocaNotR` fails there), `RelocLogged R` holds before that `alloca` step and fails after it:
    its log entry has alignment `declAlign i32 [align 4] = 4`, not `mallocAlign`.

All proofs use the three standard axioms.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RelocMappedRun

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocMappedRunExamples

open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 np8 malloc8St malloc8_step logAfter_malloc8
  nk8_after hg_facts modF4_hg reach6_main0_entry hgDf hgB0 dv8 vstep6_instr)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM lower_heap_gap heap_gapV)

/-! ## heap_gap.ll: the two `malloc(8)` heads -/

/-- The size `malloc(8)` logs. -/
abbrev n8 : N := Z.to_N (dvalue_base_int_unsigned (match dv8 with
  | DVALUE_Base b => b | _ => DVALUE_None))

theorem headMalloc_mallocI8 {x : VPos} {i : raw_id} {mi : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 i mi :: c) : (GlueF4.headMalloc x).isSome = true := by
  simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]; rfl

/-- A `malloc(8)` head is no `alloca` head (so `AllocaNotR`'s premise is vacuous there). -/
theorem mallocI8_ne_alloca {x : VPos} {i : raw_id} {mi : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 i mi :: c) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (c' : code dtyp)
    (h : x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c') : False := by
  rw [hc] at h; simp at h

set_option maxRecDepth 100000 in
/-- **A reached `malloc(8)` step** of heap_gap.ll, logging Vellvm's next id at `mallocKey x`. -/
theorem malloc8_vstep6 (F : FTab) (x : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (c : code dtyp) (hm : metadata_range mi = none) (hxc : x.top.code = mallocI8 i mi :: c) :
    VStep6 (lower heap_gapP) F x
      ⟨{ x.top with code := c }, x.callers, malloc8St x.st i,
        logAt x ⟨mallocKey x, n8, GlueF4.mallocAlign⟩⟩ :=
  ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl
      (malloc8_step F i mi hm x.top.va x.st)
      (logAfter_malloc8 F i mi x.st _ x.log (nk8 x.st) (np8 x.st)
        (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
    GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩

set_option maxRecDepth 10000 in
theorem hg_code : ∃ m1 m2 c, hgB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **heap_gap.ll's two reached `malloc(8)` steps** `x → x1 → x2`, from the entry `x` (empty log):
each is a `malloc` head, each step logs Vellvm's next id at `mallocKey`, the two keys are `8`
apart and `8`-aligned, and the two ids differ. -/
theorem hg_two : ∃ (F : FTab) (x x1 x2 : VPos),
    Reach6 heap_gapP F x ∧ Reach6 heap_gapP F x1 ∧ Reach6 heap_gapP F x2 ∧
    (∀ aid, x.log aid = none) ∧
    (∃ i mi c, x.top.code = mallocI8 i mi :: c) ∧ (∃ i mi c, x1.top.code = mallocI8 i mi :: c) ∧
    x1.log = logAt x ⟨mallocKey x, n8, GlueF4.mallocAlign⟩ ∧
    x2.log = logAt x1 ⟨mallocKey x1, n8, GlueF4.mallocAlign⟩ ∧
    LogCase x x1 ∧ LogCase x1 x2 ∧
    (mallocKey x1).toInt = (mallocKey x).toInt + 8 ∧ (8 : Int) ∣ (mallocKey x).toInt ∧
    nextAid x1 ≠ nextAid x := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, hlog, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have st1 := malloc8_vstep6 F x pId m1 _ hm1 hxc
  have hR1 := Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  have st2 := malloc8_vstep6 F ⟨{ x.top with code := mallocI8 qId m2 :: c }, x.callers,
    malloc8St x.st pId, logAt x ⟨mallocKey x, n8, GlueF4.mallocAlign⟩⟩ qId m2 c hm2 rfl
  have hR2 := Equiv.Whole.F6Mutations.Reach6.steps hR1 (.step st2 (.refl _))
  exact ⟨F, x, _, _, hR, hR1, hR2, hlog, ⟨_, _, _, hxc⟩, ⟨_, _, _, rfl⟩, rfl, rfl,
    .inr (.inr ⟨headMalloc_mallocI8 hxc, n8, rfl⟩),
    .inr (.inr ⟨headMalloc_mallocI8 (x := ⟨{ x.top with code := _ }, _, _, _⟩) rfl, n8, rfl⟩),
    nk8_after x.st pId, Equiv.Whole.RunHypF3frExamples.nk_dvd8 _,
    Equiv.Whole.AASinkExamples.np8_malloc8 x.st pId⟩

/-- **`RelocLogged` along the two steps**, from `relocLogged_of_logCase` at each: `R` meets each
head's fresh id only if that head's key is `8 mod 16`. -/
theorem hg_relocLogged {x x1 x2 : VPos} {R : N → Prop} (hlog : ∀ aid, x.log aid = none)
    (hm : ∃ i mi c, x.top.code = mallocI8 i mi :: c) (hm1 : ∃ i mi c, x1.top.code = mallocI8 i mi :: c)
    (hC : LogCase x x1) (hC1 : LogCase x1 x2)
    (h0 : R (nextAid x) → (mallocKey x).toInt % 16 = 8)
    (h1 : R (nextAid x1) → (mallocKey x1).toInt % 16 = 8) : AARelocSink.RelocLogged R x2 := by
  obtain ⟨i, mi, c, hc⟩ := hm
  obtain ⟨i1, mi1, c1, hc1⟩ := hm1
  refine relocLogged_of_logCase hC1 (fun _ hR => h1 hR) (fun id dt anns md c' h =>
    (mallocI8_ne_alloca hc1 id dt anns md c' h).elim) ?_
  refine relocLogged_of_logCase hC (fun _ hR => h0 hR) (fun id dt anns md c' h =>
    (mallocI8_ne_alloca hc id dt anns md c' h).elim) ?_
  intro aid _ hs
  rw [hlog aid] at hs; cases hs

/-- **Instance (rule 6).** On heap_gap.ll, after its two `malloc(8)` steps, at `R :=` the id of the
head whose key is `8 mod 16`: that id is logged, and `RelocLogged R` holds. -/
theorem heap_gap_relocLogged : ∃ (F : FTab) (x2 : VPos) (R : N → Prop),
    Reach6 heap_gapP F x2 ∧ (∃ aid, R aid ∧ (x2.log aid).isSome) ∧
    AARelocSink.RelocLogged R x2 := by
  obtain ⟨F, x, x1, x2, -, -, hR2, hlog, hm, hm1, e1, e2, hC, hC1, hk, hd, hne⟩ := hg_two
  by_cases h16 : (mallocKey x).toInt % 16 = 8
  · refine ⟨F, x2, (· = nextAid x), hR2, ⟨nextAid x, rfl, ?_⟩,
      hg_relocLogged hlog hm hm1 hC hC1 (fun _ => h16) (fun h => (hne h).elim)⟩
    rw [e2]; unfold logAt; rw [if_neg (Ne.symm hne), e1]; simp [logAt]
  · refine ⟨F, x2, (· = nextAid x1), hR2, ⟨nextAid x1, rfl, ?_⟩,
      hg_relocLogged hlog hm hm1 hC hC1 (fun h => (hne h.symm).elim) (fun _ => by omega)⟩
    rw [e2]; simp [logAt]

/-- **Mutation: `R` holding a head of key `0 mod 16`** (so `RelocTest` fails at that head).
After the two steps, `RelocLogged R` fails: that id's entry has a base `0 mod 16`. -/
theorem heap_gap_plain_not_relocLogged : ∃ (F : FTab) (x2 : VPos) (R : N → Prop),
    Reach6 heap_gapP F x2 ∧ ¬ AARelocSink.RelocLogged R x2 := by
  obtain ⟨F, x, x1, x2, -, -, hR2, -, -, -, e1, e2, -, -, hk, hd, hne⟩ := hg_two
  by_cases h16 : (mallocKey x).toInt % 16 = 8
  · refine ⟨F, x2, (· = nextAid x1), hR2, fun h => ?_⟩
    have hs : x2.log (nextAid x1) = some ⟨mallocKey x1, n8, GlueF4.mallocAlign⟩ := by
      rw [e2]; simp [logAt]
    obtain ⟨le, hle, -, hb⟩ := h _ rfl (by rw [hs]; rfl)
    rw [hs] at hle; cases hle
    change (mallocKey x1).toInt % 16 = 8 at hb
    omega
  · refine ⟨F, x2, (· = nextAid x), hR2, fun h => ?_⟩
    have hs : x2.log (nextAid x) = some ⟨mallocKey x, n8, GlueF4.mallocAlign⟩ := by
      rw [e2]; unfold logAt; rw [if_neg (Ne.symm hne), e1]; simp [logAt]
    obtain ⟨le, hle, -, hb⟩ := h _ rfl (by rw [hs]; rfl)
    rw [hs] at hle; cases hle
    exact h16 hb

/-! ## g7_roundtrip.ll: an `alloca` id in `R` -/

section g7
open Equiv.Whole.LdstReachedF6 (g7P g7M g7V g7Df g7B0 g7_facts modF4_g7 lower_g7 aId)
open Equiv.Whole.RunHypF3Reach (ptrT i32 al4 al8 alloca_step alloca_al)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS)

set_option maxRecDepth 100000 in
/-- **Mutation: an `alloca` id in `R`** (so `AllocaNotR` fails at that head). On g7_roundtrip.ll,
at the reached entry `x` (an `alloca i32, align 4` head) and `R := (· = nextAid x)`: `RelocLogged R`
holds at `x` (nothing is logged) and fails after the `alloca` step, whose entry has alignment `4`. -/
theorem g7_alloca_not_relocLogged : ∃ (F : FTab) (x y : VPos),
    Reach6 g7P F x ∧ VStep6 (lower g7P) F x y ∧
    (∃ id dt anns md c, x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c) ∧
    AARelocSink.RelocLogged (· = nextAid x) x ∧ ¬ AARelocSink.RelocLogged (· = nextAid x) y := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, m5, m6, c, hcode⟩ := g7_facts
  obtain ⟨F, x, hR, hx, -, hlog, -, -⟩ := reach6_main0_entry g7P g7M g7Df g7B0
    modF4_g7 (by rw [lower_g7]; decide +kernel) (by rw [lower_g7]; decide +kernel)
    (by rw [lower_g7, hgl]; decide) (by rw [lower_g7, hgl]; decide)
    (by rw [lower_g7, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7Df g7V; rfl) hargs hfind
  rw [hcode] at hx
  have hAl := alloca_al i32 4 x.st.1 rfl
  have hea : Vellvm.Semantics.Attributes.explicit_alignment [al4] = some 4 := rfl
  rw [← hea] at hAl
  have hr : RunsTo F (denote_instr ((IId aId, INSTR_Alloca i32 [al4]), m1) x.top.va) x.st ()
      (allocSt x.st aId i32 4) :=
    alloca_step F aId i32 [al4] m1 x.top.va rfl x.st _ _ hAl
  have hlp : Maps.lookup aId (locals (allocSt x.st aId i32 4)) = some _ :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hcnt : AllocaCount F [al4] x.st 1 := by unfold AllocaCount; rfl
  have hst := vstep6_instr (q := lower g7P) x.top _ _ x.callers x.st _ x.log _
    hx rfl hr ⟨1, _, _, _, hcnt, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  refine ⟨F, x, _, hR, hst, ⟨_, _, _, _, _, hx⟩, ?_, fun h => ?_⟩
  · intro aid _ hs; rw [hlog aid] at hs; cases hs
  obtain ⟨le, hle, hal, -⟩ := h (nextAid x) rfl (by simp)
  simp at hle
  rw [← hle] at hal
  have e4 : declAlign i32 [al4] = 4 := rfl
  have e8 : GlueF4.mallocAlign = 8 := rfl
  change declAlign i32 [al4] = GlueF4.mallocAlign at hal
  rw [e4, e8] at hal
  exact absurd hal (by decide)

end g7

end Equiv.Whole.RelocMappedRunExamples
