import Equiv.Whole.RelocLoggedF0
import Equiv.Whole.RelocMappedRunExamples

/-!
# Rule 6 for `RelocLoggedF0`

On heap_gap.ll at the chosen entry's table `F0 heap_gapP`, so at the glue's own table and set
`relocR heap_gapP (F0 heap_gapP)`, not at an arbitrary reached table:

* `hg_entry_F0`: `F0 heap_gapP`'s entry position is reached, at `@main`'s first block, with an empty
  log (`F0_spec` and the entry's `VMainEntry`; heap_gap has the one definition `hgDf`).
* `hg_two_F0`: from it, the two `malloc(8)` steps `x → x1 → x2` at `F0 heap_gapP`.
* `heap_gap_relocLogged_F0` (instance): after both steps, `relocLogged_F0 inF6_heap_gap` itself
  gives `RelocLogged (relocR heap_gapP (F0 heap_gapP)) x2`, and `x2`'s log holds a
  `relocR heap_gapP (F0 heap_gapP)` id, the relocated head's (one of the two keys is `8 mod 16`), so
  the conclusion is not vacuous.
* `heap_gap_plain_F0` (mutation): at `R :=` the other head's id (key `0 mod 16`), `RelocTest`
  fails (`relocTest_relocR` cannot be replaced by it) and `RelocLogged R x2` fails.

All proofs use the three standard axioms.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RelocMappedRun
open Equiv.Whole.RelocTestAA (relocR F0 F0_spec relocTest_relocR)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocLoggedF0Examples

open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 np8 malloc8St nk8_after hg_facts hgDf hgB0)
open Equiv.Whole.F6Corpus (heap_gapP lower_heap_gap inF6_heap_gap)
open Equiv.Whole.RelocMappedRunExamples (malloc8_vstep6 hg_code hg_two headMalloc_mallocI8 n8)

/-- heap_gap.ll has an entry (`hg_two`'s reached entry). -/
theorem hg_entry : ∃ e, Entry6 heap_gapP e := by
  obtain ⟨F, x, -, -, hR, -⟩ := hg_two
  obtain ⟨fv, a, s0, x0, ht, hm, -, he, hg, ha, hpin⟩ := hR
  exact ⟨(F, fv, a, s0, x0), ht, hm, he, hg, ha, hpin⟩

/-- **`F0 heap_gapP`'s entry position**: reached, at `@main`'s first block, with an empty log. -/
theorem hg_entry_F0 : ∃ x : VPos, Reach6 heap_gapP (F0 heap_gapP) x ∧
    x.top.code = hgB0.blk_code ∧ (∀ aid, x.log aid = none) := by
  obtain ⟨hdf, -, hfind, -, -⟩ := hg_facts
  obtain ⟨he, hF⟩ := F0_spec hg_entry
  obtain ⟨ht, hm, hep, hg, ha, hpin⟩ := he
  have hR : Reach6 heap_gapP (Classical.choose hg_entry).1 (Classical.choose hg_entry).2.2.2.2 :=
    ⟨_, _, _, _, ht, hm, .refl _, hep, hg, ha, hpin⟩
  rw [hF] at hR
  refine ⟨_, hR, ?_, ?_⟩
  · obtain ⟨df, b0, bs, vs, σ1, σ2, va, hd, -, -, hb, -, -, -, hx⟩ := hm
    rw [lower_heap_gap, hdf, List.mem_singleton] at hd
    subst hd
    rw [hfind] at hb; cases hb
    rw [hx]; rfl
  · obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, -, -, hx⟩ := hm
    intro aid; rw [hx]

set_option maxRecDepth 100000 in
/-- **heap_gap.ll's two `malloc(8)` steps at `F0 heap_gapP`** (`hg_two` at the chosen table). -/
theorem hg_two_F0 : ∃ (x x1 x2 : VPos),
    Reach6 heap_gapP (F0 heap_gapP) x ∧ Reach6 heap_gapP (F0 heap_gapP) x1 ∧
    Reach6 heap_gapP (F0 heap_gapP) x2 ∧ (∀ aid, x.log aid = none) ∧
    (∃ i mi c, x.top.code = mallocI8 i mi :: c) ∧ (∃ i mi c, x1.top.code = mallocI8 i mi :: c) ∧
    x1.log = logAt x ⟨mallocKey x, n8, GlueF4.mallocAlign⟩ ∧
    x2.log = logAt x1 ⟨mallocKey x1, n8, GlueF4.mallocAlign⟩ ∧
    LogCase x x1 ∧ LogCase x1 x2 ∧
    (mallocKey x1).toInt = (mallocKey x).toInt + 8 ∧ nextAid x1 ≠ nextAid x := by
  obtain ⟨m1, m2, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨x, hR, hx, hlog⟩ := hg_entry_F0
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have st1 := malloc8_vstep6 (F0 heap_gapP) x pId m1 _ hm1 hxc
  have hR1 := Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  have st2 := malloc8_vstep6 (F0 heap_gapP) ⟨{ x.top with code := mallocI8 qId m2 :: c }, x.callers,
    malloc8St x.st pId, logAt x ⟨mallocKey x, n8, GlueF4.mallocAlign⟩⟩ qId m2 c hm2 rfl
  have hR2 := Equiv.Whole.F6Mutations.Reach6.steps hR1 (.step st2 (.refl _))
  exact ⟨x, _, _, hR, hR1, hR2, hlog, ⟨_, _, _, hxc⟩, ⟨_, _, _, rfl⟩, rfl, rfl,
    .inr (.inr ⟨headMalloc_mallocI8 hxc, n8, rfl⟩),
    .inr (.inr ⟨headMalloc_mallocI8 (x := ⟨{ x.top with code := _ }, _, _, _⟩) rfl, n8, rfl⟩),
    nk8_after x.st pId, Equiv.Whole.AASinkExamples.np8_malloc8 x.st pId⟩

/-- `RelocTest` at a reached `malloc(8)` head, read at its key. -/
theorem relocR_iff {x : VPos} (hR : Reach6 heap_gapP (F0 heap_gapP) x)
    (hm : ∃ i mi c, x.top.code = mallocI8 i mi :: c) :
    relocR heap_gapP (F0 heap_gapP) (nextAid x) ↔ (mallocKey x).toInt % 16 = 8 := by
  obtain ⟨i, mi, c, hc⟩ := hm
  exact relocTest_relocR inF6_heap_gap x hR (headMalloc_mallocI8 hc)

/-- **Instance (rule 6).** On heap_gap.ll at `F0 heap_gapP`, after both `malloc(8)` steps:
`RelocLogged (relocR heap_gapP (F0 heap_gapP)) x2` by `relocLogged_F0` itself, and a
`relocR` id is logged at `x2`, so the conclusion is not vacuous. -/
theorem heap_gap_relocLogged_F0 : ∃ x2 : VPos, Reach6 heap_gapP (F0 heap_gapP) x2 ∧
    (∃ aid, relocR heap_gapP (F0 heap_gapP) aid ∧ (x2.log aid).isSome) ∧
    AARelocSink.RelocLogged (relocR heap_gapP (F0 heap_gapP)) x2 := by
  obtain ⟨x, x1, x2, hR, hR1, hR2, -, hm, hm1, e1, e2, -, -, hk, hne⟩ := hg_two_F0
  refine ⟨x2, hR2, ?_, relocLogged_F0 inF6_heap_gap x2 hR2⟩
  by_cases h16 : (mallocKey x).toInt % 16 = 8
  · refine ⟨nextAid x, (relocR_iff hR hm).2 h16, ?_⟩
    rw [e2]; unfold logAt; rw [if_neg (Ne.symm hne), e1]; simp [logAt]
  · refine ⟨nextAid x1, (relocR_iff hR1 hm1).2 ?_, ?_⟩
    · have hd : (8 : Int) ∣ (mallocKey x).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
      omega
    · rw [e2]; simp [logAt]

/-- **Mutation (rule 6).** On heap_gap.ll at `F0 heap_gapP`, at `R :=` the id of the head whose key
is `0 mod 16`: `RelocTest` fails at `R`, and `RelocLogged R` fails after both steps (that id's entry
has a base `0 mod 16`). So `relocLogged_F0` cannot be stated at a set that holds a plain `malloc`
id. -/
theorem heap_gap_plain_F0 : ∃ (x2 : VPos) (R : N → Prop), Reach6 heap_gapP (F0 heap_gapP) x2 ∧
    ¬ OtherIntrMallocAA.RelocTest heap_gapP (F0 heap_gapP) R ∧
    ¬ AARelocSink.RelocLogged R x2 := by
  obtain ⟨x, x1, x2, hR, hR1, hR2, -, hm, hm1, e1, e2, -, -, hk, hne⟩ := hg_two_F0
  have hd : (8 : Int) ∣ (mallocKey x).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (mallocKey x).toInt % 16 = 8
  · obtain ⟨i, mi, c, hc⟩ := hm1
    refine ⟨x2, (· = nextAid x1), hR2, fun hT => ?_, fun h => ?_⟩
    · have hb := (hT x1 hR1 (headMalloc_mallocI8 hc)).1 rfl
      change (mallocKey x1).toInt % 16 = 8 at hb
      omega
    · have hs : x2.log (nextAid x1) = some ⟨mallocKey x1, n8, GlueF4.mallocAlign⟩ := by
        rw [e2]; simp [logAt]
      obtain ⟨le, hle, -, hb⟩ := h _ rfl (by rw [hs]; rfl)
      rw [hs] at hle; cases hle
      change (mallocKey x1).toInt % 16 = 8 at hb
      omega
  · obtain ⟨i, mi, c, hc⟩ := hm
    refine ⟨x2, (· = nextAid x), hR2, fun hT => h16 ((hT x hR (headMalloc_mallocI8 hc)).1 rfl), fun h => ?_⟩
    have hs : x2.log (nextAid x) = some ⟨mallocKey x, n8, GlueF4.mallocAlign⟩ := by
      rw [e2]; unfold logAt; rw [if_neg (Ne.symm hne), e1]; simp [logAt]
    obtain ⟨le, hle, -, hb⟩ := h _ rfl (by rw [hs]; rfl)
    rw [hs] at hle; cases hle
    exact h16 hb

end Equiv.Whole.RelocLoggedF0Examples
