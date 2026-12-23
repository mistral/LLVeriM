import Equiv.Whole.UBFreeOracleIndepAFinal
import Equiv.Whole.UBFreeOracleIndepACor
import Equiv.Whole.UBFreeOracleIndepAAuxGlobStep
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepTerm
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepOps
import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.UBFreeOracleIndepARootOffFnAssembly

/-!
# Oracle independence (A): `ubfreeL_of_zero` and `equiv_F4_of_ubfreeZ`, unconditional

AFinal's `ubfreeL_of_zero_of_open` takes two hypotheses (`GlobMemStep`, `FreeArgOff0Stmt`).
The `envAvoidReach`/`envArgsAvoidReach` hypotheses are already filled in. This file fills each of
them with the already-proved pieces, and keeps as binder only the leaf-level case Prop:

* `GlobMemStep` is proved outright: `globMemStep` below is
  `UBFreeOracleIndepAAux.globMemStep_of_loadOp globFnStepLoadCase globFnStepOpCase`.
* `FreeArgOff0Stmt` is `UBFreeOracleIndepARootOff.freeArgOff0_of_rootOff0` at `rootOff0_of_reach`.
  Five of its six cases are proved there: `startCase0`, `initCase0`,
  `envStepCase0`, `fnResumeCase0`, `envResumeCase0`. The sixth, `FnStepCase0`, is
  `UBFreeOracleIndepARootOffFnAssembly.fnStepCase0`. `FreeArgOff0Stmt` is
  the one constant, StepAlloc's, which RootOff exports.

## Leaf case (all closed)

* `hR0`: `UBFreeOracleIndepARootOff.FnStepCase0` (fnStep keeps `RootOff0W`), proved by
  `UBFreeOracleIndepARootOffFnAssembly.fnStepCase0`.

Every leaf is closed. `ubfreeL_of_zero` and `equiv_F4_of_ubfreeZ` below are unconditional.

* `ubfreeL_of_zero_of_leaves`: `ubfreeL_of_zero_stmt` from the one leaf.
* `equiv_F4_of_ubfreeZ_of_leaves`: `equiv_F4_of_ubfreeZ_stmt` from the same leaf.
* `ubfreeL_of_zero : ubfreeL_of_zero_stmt` and `equiv_F4_of_ubfreeZ : equiv_F4_of_ubfreeZ_stmt`:
  the two above at `fnStepCase0`, unconditional.

Rule 6: no statement is added or changed. The leaf is the existing case Prop, with its rule-6
pair in its own file (`UBFreeOracleIndepARootOff`'s `UBFreeOracleIndepARootOffExamples`);
`GlobMemStep`'s arms keep theirs (`UBFreeOracleIndepAAuxGlobStep`: `memGlobKeep_pushFrame_empty`,
`not_memGlobKeep_dead`; `UBFreeOracleIndepAAuxGlobFnStepTerm`: `memGlobKeep_ret_empty`,
`not_memGlobKeep_endAll_unowned`). The conclusions' rule 6 is `UBFreeOracleIndep`'s
(`ubfreeL_of_zero_stmt`) and `UBFreeOracleIndepACorExamples` (`equiv_F4_of_ubfreeZ_stmt`).

No new definition. No `sorry`; standard axioms only.
LLVM2Lean side: llvm2lean 0.4.1 and FVM 0.6.0.
-/

namespace Equiv.Whole.UBFreeOracleIndepAClose

set_option autoImplicit false

/-- **`FreeArgOff0Stmt` from the one open `rootoff` case**: `rootOff0_of_reach` with the five
proved cases of `UBFreeOracleIndepARootOff` filled, then `freeArgOff0_of_rootOff0`. -/
theorem freeArgOff0_of_fnStep0 (hR0 : UBFreeOracleIndepARootOff.FnStepCase0) :
    UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt :=
  UBFreeOracleIndepARootOff.freeArgOff0_of_rootOff0
    (UBFreeOracleIndepARootOff.rootOff0_of_reach UBFreeOracleIndepARootOff.startCase0
      UBFreeOracleIndepARootOff.initCase0 hR0 UBFreeOracleIndepARootOff.envStepCase0
      UBFreeOracleIndepARootOff.fnResumeCase0 UBFreeOracleIndepARootOff.envResumeCase0)

/-- **`GlobMemStep`, proved**: `UBFreeOracleIndepAAuxGlobFnStepTerm`'s `globMemStep_of_loadOp` with load and
op arms (`UBFreeOracleIndepAAuxGlobFnStepOps`). -/
theorem globMemStep : UBFreeOracleIndepAAux.GlobMemStep :=
  UBFreeOracleIndepAAux.globMemStep_of_loadOp UBFreeOracleIndepAAux.globFnStepLoadCase
    UBFreeOracleIndepAAux.globFnStepOpCase

/-- **(A) from its leaf**: `UBFreeOracleIndepAFinal.ubfreeL_of_zero_of_open` with every
proved piece filled. What remains is the one open leaf case, `UBFreeOracleIndepARootOff`'s `FnStepCase0`. -/
theorem ubfreeL_of_zero_of_leaves (hR0 : UBFreeOracleIndepARootOff.FnStepCase0) :
    UBFreeOracleIndep.ubfreeL_of_zero_stmt :=
  UBFreeOracleIndepAFinal.ubfreeL_of_zero_of_open globMemStep (freeArgOff0_of_fnStep0 hR0)

/-- **The payoff corollary from (A)'s leaf**: `.A.cor`'s `equiv_F4_of_ubfreeZ_of_A` at
`ubfreeL_of_zero_of_leaves` (same binder). -/
theorem equiv_F4_of_ubfreeZ_of_leaves (hR0 : UBFreeOracleIndepARootOff.FnStepCase0) :
    UBFreeOracleIndepACor.equiv_F4_of_ubfreeZ_stmt :=
  UBFreeOracleIndepACor.equiv_F4_of_ubfreeZ_of_A (ubfreeL_of_zero_of_leaves hR0)

/-! ## (A), unconditional

The leaf `FnStepCase0` is `UBFreeOracleIndepARootOffFnAssembly.fnStepCase0`
(`fnStepCase0_of_arms3` at `callArm0`, `instArm0`, `jumpArm0`). -/

/-- **(A), oracle independence at `Orc.zero`**: `UBFreeOracleIndep.ubfreeL_of_zero_stmt`, with no
open hypothesis. -/
theorem ubfreeL_of_zero : UBFreeOracleIndep.ubfreeL_of_zero_stmt :=
  ubfreeL_of_zero_of_leaves UBFreeOracleIndepARootOffFnAssembly.fnStepCase0

/-- **F4 equivalence from UB-freedom and no oom at `Orc.zero`**: `.A.cor`'s
`equiv_F4_of_ubfreeZ_stmt`, with no open hypothesis.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_of_ubfreeZ : UBFreeOracleIndepACor.equiv_F4_of_ubfreeZ_stmt :=
  equiv_F4_of_ubfreeZ_of_leaves UBFreeOracleIndepARootOffFnAssembly.fnStepCase0

end Equiv.Whole.UBFreeOracleIndepAClose
