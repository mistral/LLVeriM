import Equiv.Whole.F0
import Equiv.Corr.FragmentExamples

/-! # Non-vacuity of the statements' hypotheses

On corpus programs, every hypothesis of `equiv_F0`/`equiv_F1` holds and LLVM2Lean's start
(`startL`) succeeds, so `E1` is not vacuous through a missing `main` or a rejected prototype:
`poison_br.ll` (F0, `i32 main()`) and `recurse.ll` (F1, calls). The whole-run examples with
expected observations (rule 6) come with the examples list. -/

namespace Equiv.Whole.Examples
open Equiv.Whole Equiv.Corr.Examples Equiv.Corr.FragmentExamples

example : (startL poisonBrM "poison_br.ll").isSome = true := by decide +kernel
example : (startL recurseM "recurse.ll").isSome = true := by decide +kernel

/-- `equiv_F0`'s hypotheses hold on `poison_br.ll`. -/
example : Equiv.Fragment.InF0 poisonBrP ∧ Equiv.Corr.CorrP poisonBrP poisonBrM ∧
    FileOk "poison_br.ll" := ⟨inF0_poisonBr, corrP_poisonBr, by unfold FileOk; decide +kernel⟩

/-- `equiv_F1`'s hypotheses hold on `recurse.ll`. -/
example : Equiv.Fragment.InF1 recurseP ∧ Equiv.Corr.CorrP recurseP recurseM ∧
    FileOk "recurse.ll" := ⟨inF1_recurse, corrP_recurse, by unfold FileOk; decide +kernel⟩

end Equiv.Whole.Examples
