import Equiv.Whole.UBFreeOracleIndepBRun
import Equiv.Whole.UBFreeOracleIndepBFnStep
import Equiv.Whole.UBFreeOracleIndepBInst
import Equiv.Whole.UBFreeOracleIndepBCtl
import Equiv.Whole.UBFreeOracleIndepBEnv
import Equiv.Whole.UBFreeOracleIndepBEnvResume
import Equiv.Whole.UBFreeOracleIndepBResume
import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Whole.UBFreeOracleIndepBMemOps

/-!
# Oracle independence (B), M3 closed

This file wires the proved M3 shares into share G's frame-level statements, with no
hypothesis, so M3 is closed.

* `fnStep_ok`: `FnStepStmt` (share D's `fnStep_selfAA`) from share I's `inst_ok` (with share H's
  `loadLeaf`/`storeLeaf`), J's `jump_ok`, K's `beginCall_closed` (the run at
  `cfg.bulkLimit = none`) and `leave_ok` (with H's `frameLeaf`).
* `envResume_stmt`: `EnvResumeStmt` from share E's `envResume_self`.
* `runM_ok`: `RunMStmt` (share G's `runM_sem_of`) from C's `init_self`, `fnStep_ok`, E's
  `envStep_selfB`, K's `resume_ok` and `envResume_stmt`.

Nothing here states anything new: each theorem's type is a statement already fixed in
`UBFreeOracleIndepBRun.lean`.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

section
variable [Who]

omit [Who] in
/-- **`EnvResumeStmt`** from share E's `envResume_self`. -/
theorem envResume_stmt : EnvResumeStmt :=
  fun m A hm hd e r he hr => envResume_self m A hm hd e r he hr

/-- **`FnStepStmt`, closed**: share D's `fnStep_selfAA` over the proved leaves, with share K's
`beginCall_closed` (every `cfg` with `cfg.bulkLimit = none`). No hypothesis. -/
theorem fnStep_ok : FnStepStmt :=
  fnStep_selfAA (inst_ok loadLeaf storeLeaf) jump_ok beginCall_closed (leave_ok frameLeaf)

/-- **`RunMStmt`, closed** (M3): share G's `runM_sem_of` over the proved shares, from `fnStep_ok`.
No hypothesis. -/
theorem runM_ok : RunMStmt :=
  runM_sem_of init_self fnStep_ok envStep_selfB (resume_ok frameLeaf) envResume_stmt

end

end Equiv.Whole.UBFreeOracleIndepB
