import Equiv.Whole.ArgvStrOracle6ExamplesPco
import Equiv.Whole.ArgvStrSimTopPcoExamples

/-!
# `ptr_callee_out.ll`: the two fixture copies are the same

`ArgvStrOracle6ExamplesPco` has local copies of `pcoP`/`pcoV`. These
theorems bridge the copies by `rfl`, so they cannot drift apart. They also bridge LLVM2Lean's
module: `oPR`, `pco_agree` and `pco_reach_mem` are stated at `ArgvStrChainCallerExamples.pcoM`, and
`ArgvStrSimTopPcoExamples.pcoM` is the same module.

Rule 6: each bridge is an instance. The mutation `pcoM_ne_mut` shows that the module equality has
content: the mutant `ptr_callee_out_mut.ll` is a different module.
-/

namespace Equiv.Whole.ArgvStrEq.Oracle6Examples

theorem pcoP_eq_simTop : pcoP = ArgvStrSimTopPcoExamples.pcoP := rfl

theorem pcoV_eq_simTop : pcoV = ArgvStrSimTopPcoExamples.pcoV := rfl

theorem pcoM_eq_simTop :
    ArgvStrChainCallerExamples.pcoM = ArgvStrSimTopPcoExamples.pcoM := rfl

/-- Mutation: the mutant module is not `pcoM`. At the same oracle and input, the two runs return
`i32 1` and `i32 0` (`run_pco_x`, `run_pcoMut_x`). -/
theorem pcoM_ne_mut : ArgvStrChainCallerExamples.pcoM ≠ ArgvStrSimTopPcoExamples.pcoMutM := by
  intro h
  have h1 := ArgvStrSimTopPcoExamples.run_pco_x
  have h0 := ArgvStrSimTopPcoExamples.run_pcoMut_x
  rw [← pcoM_eq_simTop, h] at h1
  rw [h1] at h0
  simp at h0

end Equiv.Whole.ArgvStrEq.Oracle6Examples
