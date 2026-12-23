import Equiv.Whole.HeadlineF6
import Equiv.Whole.StepPartsF6a
import Equiv.Whole.GlueF6GeneralAssembly

/-! # The F6a ∧ NoPtrGlob6 headline, proved

`equiv_F6a_noPtrGlob` proves `HeadlineF6.equiv_F6a_noPtrGlob_stmt`. The statement is
`F6.equiv_F6a_stmt` with the scope premise `EntryF6.NoPtrGlob6 p = true` added.

The proof is the assembly `HeadlineF6.of_stepPartsS` (= 
`GlueF6OracleParts.equiv_F6a_noPtrGlob_of_stepPartsS`) applied to the step parts
`StepPartsF6.stepParts6_of_F6a`. `stepParts6_of_F6a` takes `EntrySealedP p` (its `hS0`), and
the scoped assembly supplies it at `NoPtrGlob6` programs through
`entrySealedP_of_noPtrGlob6`. Axioms: propext, Classical.choice, Quot.sound.

The statement's rule-6 pair (`HeadlineF6Examples.instance_PA` / `mutation_PB`) is in
HeadlineF6.lean.

**The general F6a headline**: `equiv_F6a : F6.equiv_F6a_stmt`, with no `NoPtrGlob6` premise.
It is `GlueF6GeneralAssembly.equiv_F6a_general` (the entry with pointer globals, every leaf
proved) applied to the same step parts `stepParts6_of_F6a`, whose `EntrySealedP p` premise the
general assembly supplies at every `InF6` program (`entrySealedP_of_F6` with
`globInitPtr6_of_F6`). `F6.equiv_F6a_stmt` is the statement of F6.lean (without
`scalarParamsD6`); it is not restated here. `equiv_F6a_noPtrGlob` also follows from it through
`HeadlineF6.of_equiv_F6a`. Axioms: propext, Classical.choice, Quot.sound. -/

namespace Equiv.Whole.HeadlineF6

/-- **F6a headline at the scope premise `NoPtrGlob6`.**
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F6a_noPtrGlob : equiv_F6a_noPtrGlob_stmt :=
  of_stepPartsS (fun _ _ _ => StepPartsF6.stepParts6_of_F6a)

/-- **F6a headline, any globals**: `F6.equiv_F6a_stmt` with no scope premise.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F6a : F6.equiv_F6a_stmt :=
  GlueF6GeneralAssembly.equiv_F6a_general
    (fun _ _ _ hpa hc hC hrun hS0 => StepPartsF6.stepParts6_of_F6a hpa hc hC hrun hS0)

end Equiv.Whole.HeadlineF6
