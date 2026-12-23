import Equiv.Whole.AARelocSinkHead
import Equiv.Whole.AARelocSinkExamples

/-!
# Rule 6 for `AARelocSinkHead`

* **Mutation** `not_notReloc_ptrtoint_at`: on Vellvm's run of `heap_gap.ll`, at the reached `ptrtoint`
  of the relocated `malloc(8)` block, the head-local link of `notRelocVal_ptrtoint_at` holds at the
  observed id (with `R := (· = aid)`), the conclusion `¬ R aid` is false, and the sink fires: the
  premise `hB` is what fails, so the `_at` form is not vacuous.
* **Instance** `notReloc_ptrtoint_at_inst`: at the reached `ptrtoint` of the 16-aligned block, the
  sink does not fire and `notRelocVal_ptrtoint_at` gives `¬ RelocAid x aid` for the observed id.
-/

namespace Equiv.Whole.AARelocSinkHeadExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
open Equiv.Whole.AARelocSink
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.AARelocSinkExamples
set_option autoImplicit false

/-- **Mutation** of the `_at` forms: at the reached `ptrtoint` of `heap_gap.ll`'s relocated block,
the link at the observed id holds for `R := (· = aid)` and `¬ R aid` is false, so the sink fires
(`hB` fails exactly there). -/
theorem not_notReloc_ptrtoint_at : ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
    x.top.code = p2i d y m :: c ∧
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    ((fun b => b = aid) aid → RelocAid x aid) ∧ BadAddrObsAA (RelocAid x) F x := by
  obtain ⟨F, x, d, y, m, c, a, aid, hR, hc, hy, hB, hN⟩ := heap_gap_ptrtoint_reloc
  refine ⟨F, x, d, y, m, c, a, aid, hR, hc, hy, fun _ => ?_, hB⟩
  exact Classical.byContradiction fun hn => hN fun p aid' hp hpa => by
    cases hp; cases hpa; exact hn

/-- **Instance** of the `_at` forms: at the reached `ptrtoint` of `heap_gap.ll`'s 16-aligned block,
the sink does not fire and `notRelocVal_ptrtoint_at` (identity link) excludes the observed id. -/
theorem notReloc_ptrtoint_at_inst : ∃ F x d y m c a aid, Reach6 heap_gapP F x ∧
    x.top.code = p2i d y m :: c ∧
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    ¬ BadAddrObsAA (RelocAid x) F x ∧ ¬ RelocAid x aid := by
  obtain ⟨F, x, d, y, m, c, a, aid, hR, hc, hy, hB, hN⟩ := heap_gap_ptrtoint_notReloc
  refine ⟨F, x, d, y, m, c, a, aid, hR, hc, hy, hB,
    notRelocVal_ptrtoint_at (R := RelocAid x) hB hc (v := DVALUE_Base (DVALUE_Pointer (a, some [aid])))
      ?_ rfl rfl id⟩
  simp only [Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2]
  simpa [Equiv.Sim.VInstr.atomVal] using hy

end Equiv.Whole.AARelocSinkHeadExamples
