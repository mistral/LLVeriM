import Equiv.Whole.RelocMappedRunMalloc
import Equiv.Whole.AASinkExamples

/-!
# Rule 6 for `RelocMappedRun.libCallStep_log_cases` (heap_gap.ll, Vellvm's run)

* Instance `heap_gap_malloc_log`: at the reached first `malloc(8)` head of heap_gap.ll, the
  `LibCallStep` lands in the `malloc` disjunct, and the logged entry's base is `nk8`, i.e.
  `RunHypF3.nextAddr x.st.1 8` (`malloc_log_base`), with alignment `mallocAlign`.
* Mutation `heap_gap_malloc_log_ne`: at that step the log changes (the entry is new: the entry
  position's log is empty), so the first disjunct, "the log is kept", is false there, and the
  conclusion's second disjunct is what carries the step.
-/

namespace Equiv.Whole.RelocMappedRun.Examples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASinkExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The `LibCallStep` of a `malloc(8)` head (`vstep6_malloc8`'s library disjunct). -/
theorem libCallStep_malloc8 (F : FTab) (x : VPos) (y : raw_id) (m : List (metadata dtyp))
    (hm : metadata_range m = none) (c : code dtyp) (hxc : x.top.code = mallocI8 y m :: c) :
    GlueF4.LibCallStep F x (mallocPos x y c) :=
  GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl
    (malloc8_step F y m hm x.top.va x.st)
    (logAfter_malloc8 F y m x.st _ x.log (nk8 x.st) (np8 x.st) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _))

/-- heap_gap.ll's entry and its first `malloc(8)` step, reached. -/
theorem heap_gap_first_malloc : ∃ F x c m, Reach6 heap_gapP F x ∧ (∀ aid, x.log aid = none) ∧
    x.top.code = mallocI8 pId m :: c ∧ GlueF4.LibCallStep F x (mallocPos x pId c) := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, -⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, hlog, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c) := by
    rw [hx, hcode]
  exact ⟨F, x, _, m1, hR, hlog, hxc, libCallStep_malloc8 F x pId m1 hm1 _ hxc⟩

/-- **Instance**: the reached `malloc` step is in `libCallStep_log_cases`' `malloc` disjunct: the
head is a `malloc`, and the new entry at `next_provenance` is `mLog (nk8 x.st)` (alignment
`mallocAlign`), whose base is `nextAddr x.st.1 8` (`malloc_log_base`). -/
theorem heap_gap_malloc_log : ∃ F x y, Reach6 heap_gapP F x ∧ GlueF4.LibCallStep F x y ∧
    (GlueF4.headMalloc x).isSome = true ∧ y.log (np8 x.st) = some (mLog (nk8 x.st)) ∧
    (nk8 x.st).toInt = nextAddr x.st.1 8 := by
  obtain ⟨F, x, c, m, hR, -, hxc, hs⟩ := heap_gap_first_malloc
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  refine ⟨F, x, _, hR, hs, ?_, by simp, malloc_log_base _⟩
  simp [GlueF4.headMalloc, hxc, hM]

/-- **Mutation**: at that step the log is not kept, so the first disjunct fails and the case
split is not vacuous. -/
theorem heap_gap_malloc_log_ne : ∃ F x y, Reach6 heap_gapP F x ∧ GlueF4.LibCallStep F x y ∧
    y.log ≠ x.log := by
  obtain ⟨F, x, c, m, hR, hlog, -, hs⟩ := heap_gap_first_malloc
  refine ⟨F, x, _, hR, hs, fun h => ?_⟩
  have := congrFun h (np8 x.st)
  simp [hlog] at this

end Equiv.Whole.RelocMappedRun.Examples
