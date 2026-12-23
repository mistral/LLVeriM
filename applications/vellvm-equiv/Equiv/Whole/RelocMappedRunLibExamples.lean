import Equiv.Whole.RelocMappedRunLib
import Equiv.Whole.RelocMappedRunMallocExamples

/-!
# Rule 6 for `RelocMappedRun.libLogStep_of_inF6` (heap_gap.ll, Vellvm's run)

* Instance `heap_gap_libLogStep`: at heap_gap.ll's reached first `malloc(8)` step,
  `libLogStep_of_inF6 inF6_heap_gap` lands in `LibLogStep`'s `malloc` disjunct (the log is not
  kept there, `heap_gap_malloc_log_ne`), so the new log is `logAt x ⟨mallocKey x, n, mallocAlign⟩`.
* Mutation `not_libLogStepAl_heap_gap`: `LibLogStep` with a wrong alignment (`LibLogStepAl 16`
  in place of `mallocAlign = 8`) is false at heap_gap.ll's table, so the alignment in the
  conclusion is read off the run, not chosen freely.
-/

namespace Equiv.Whole.RelocMappedRunLibExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RelocMappedRun
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `LibLogStep` with the `malloc` entry's alignment replaced by `al` (the mutation's shape;
`LibLogStepAl p F GlueF4.mallocAlign` is `LibLogStep p F`). -/
def LibLogStepAl (p : Equiv.Fragment.Prog) (F : FTab) (al : N) : Prop :=
  ∀ x y : VPos, Reach6 p F x → GlueF4.LibCallStep F x y →
    y.log = x.log ∨
    ((GlueF4.headMalloc x).isSome = true ∧ ∃ n : N, y.log = logAt x ⟨mallocKey x, n, al⟩)

example (p : Equiv.Fragment.Prog) (F : FTab) :
    LibLogStepAl p F GlueF4.mallocAlign = LibLogStep p F := rfl

/-- **Instance**: at heap_gap.ll's reached first `malloc(8)` step, `libLogStep_of_inF6` gives the
`malloc` disjunct, with the entry `⟨mallocKey x, n, mallocAlign⟩` at `nextAid x`. -/
theorem heap_gap_libLogStep : ∃ F x y, Reach6 F6Corpus.heap_gapP F x ∧
    GlueF4.LibCallStep F x y ∧ (GlueF4.headMalloc x).isSome = true ∧
    ∃ n : N, y.log = logAt x ⟨mallocKey x, n, GlueF4.mallocAlign⟩ := by
  obtain ⟨F, x, c, m, hR, hlog, -, hs⟩ := RelocMappedRun.Examples.heap_gap_first_malloc
  refine ⟨F, x, _, hR, hs, ?_⟩
  rcases libLogStep_of_inF6 F6Corpus.inF6_heap_gap F x _ hR hs with h | h
  · exfalso
    have := congrFun h (F6Mutations.np8 x.st)
    simp [hlog] at this
  · exact h

/-- **Mutation**: with alignment `16` in place of `mallocAlign`, the statement is false at
heap_gap.ll's table: the reached `malloc` step logs alignment `8`. -/
theorem not_libLogStepAl_heap_gap : ∃ F, ¬ LibLogStepAl F6Corpus.heap_gapP F 16 := by
  obtain ⟨F, x, c, m, hR, hlog, -, hs⟩ := RelocMappedRun.Examples.heap_gap_first_malloc
  refine ⟨F, fun hA => ?_⟩
  rcases libLogStep_of_inF6 F6Corpus.inF6_heap_gap F x _ hR hs with h | ⟨-, n, hy⟩
  · have := congrFun h (F6Mutations.np8 x.st)
    simp [hlog] at this
  · rcases hA x _ hR hs with h | ⟨-, n', h'⟩
    · have := congrFun (hy.symm.trans h) (nextAid x)
      simp [logAt, hlog] at this
    · have := congrFun (hy.symm.trans h') (nextAid x)
      simp [logAt, GlueF4.mallocAlign] at this
      exact absurd this.2 (by decide)

end Equiv.Whole.RelocMappedRunLibExamples
