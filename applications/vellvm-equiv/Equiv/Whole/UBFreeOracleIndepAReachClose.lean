import Equiv.Whole.UBFreeOracleIndepABase
import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.UBFreeOracleIndepAReachResume
import Equiv.Whole.UBFreeOracleIndepAEnvCase
import Equiv.Whole.UBFreeOracleIndepAEnv
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAAux
import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepAStack

/-!
# `invOwn4_of_reach` with the proved cases filled

`UBFreeOracleIndepAReach.invOwn4_of_reach` takes six named cases. Some are proved, so this file fills them in and leaves only the open ones as hypotheses:

| case | discharged by | open hypothesis left |
|---|---|---|
| `StartCase` | `startCase`, from `UBFreeOracleIndepABase`'s `invOwn4_start : invOwn4_start_stmt` (`startCase_of`) | none |
| `InitCase` | `UBFreeOracleIndepAReachInit`'s `initCase` | none |
| `FnStepCase` | `UBFreeOracleIndepAFnStep`'s `fnStep_case_of`, with `UBFreeOracleIndepAAux`'s `auxReach_stmt` | `BeginCallOwnCase`, `RetOwnCase` (`UBFreeOracleIndepABeginCall` / `UBFreeOracleIndepAFnStepRet`), `auxReach_stmt` |
| `EnvStepCase` | `UBFreeOracleIndepAEnvCase`'s `envStepCase_of`, with `UBFreeOracleIndepAEnvFacts`' `envReachFacts_of_reach` and `UBFreeOracleIndepAAux`'s `builtinExecKeeps_of_aux` | `auxReach_stmt` (`UBFreeOracleIndepAAux`) |
| `FnResumeCase` | `UBFreeOracleIndepAReachResume`'s `fnResumeCase_of` | `ResumeF4Stmt` |
| `EnvResumeCase` | `UBFreeOracleIndepAEnvCase`'s `envResumeCase` | none |

* `startCase_of : invOwn4_start_stmt → StartCase`, the two statements' quantifiers rearranged,
  and `startCase : StartCase`;
* `invOwn4_of_reach'`: `invOwn4_stmt` from the four open hypotheses above;
* `noDangling4_of_reach'`: `noDangling4_stmt` from the same, with .env's `noDangling4_of_inv`.
* `invOwn4_of_open` / `noDangling4_of_open`: the same conclusions with
  `UBFreeOracleIndepAEnvFacts` filled in, so `EnvReachFacts` is gone and `BuiltinExecKeeps` is `UBFreeOracleIndepAAux`'s
  `builtinExecKeeps_of_aux` (not `UBFreeOracleIndepAEnvFacts`' `ReachNullOk`). Open: `FnStepCase`,
  `ResumeF4Stmt`, `auxReach_stmt` (`UBFreeOracleIndepAAux`'s `Mem.Wf ∧ GlobOk` along `ReachL`).
* `invOwn4_of_aux` / `noDangling4_of_aux`: the same with `UBFreeOracleIndepAFnStep`'s `fnStep_case_of` filled in, so
  `FnStepCase` is replaced by its two named cases `BeginCallOwnCase` and `RetOwnCase`.
* `invOwn4_of_glob` / `noDangling4_of_glob`: the same with `UBFreeOracleIndepAStack`'s `resumeF4_of_reach` filled in
  (so `ResumeF4Stmt` is gone) and `auxReach_stmt` replaced by `UBFreeOracleIndepAAux`'s `auxReach_of_cases`, whose
  `ResumeCopiesCase` is `resumeCopiesCase_of resumeF4_of_reach`. Open: `BeginCallOwnCase`,
  `RetOwnCase` (`UBFreeOracleIndepABeginCall` / `UBFreeOracleIndepAFnStepRet`), `GlobStartCase`, `GlobStepCase`.

No `sorry`. This file defines no case and restates no statement.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReachClose

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAEnvCase

set_option autoImplicit false

/-- **`StartCase` from `UBFreeOracleIndepABase`'s statement**: `invOwn4_start_stmt` with its setting read off
`InSetting`. -/
theorem startCase_of (h : invOwn4_start_stmt) : StartCase :=
  fun m f args o ⟨p, file, hset, hst, _⟩ l c s hr => h p m file hset f args hst o l c s hr

/-- **`StartCase`**, proved (`UBFreeOracleIndepABase`'s `invOwn4_start`). -/
theorem startCase : StartCase := startCase_of invOwn4_start

/-- **(a), with the proved cases filled**: `invOwn4_stmt` from `FnStepCase`, `ResumeF4Stmt`
and `UBFreeOracleIndepAEnvCase`'s `EnvReachFacts`/`BuiltinExecKeeps`. -/
theorem invOwn4_of_reach' (hF : FnStepCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt) (hR : EnvReachFacts)
    (hX : BuiltinExecKeeps) : invOwn4_stmt :=
  invOwn4_of_reach startCase UBFreeOracleIndepAReachInit.initCase hF (envStepCase_of hR hX)
    (UBFreeOracleIndepAReachResume.fnResumeCase_of hSusp) envResumeCase

/-- **(a) and (b), with the proved cases filled**: `noDangling4_stmt` from the same hypotheses
as `invOwn4_of_reach'`, with .env's `noDangling4_of_inv`. -/
theorem noDangling4_of_reach' (hF : FnStepCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt) (hR : EnvReachFacts)
    (hX : BuiltinExecKeeps) : noDangling4_stmt :=
  noDangling4_of_reach startCase UBFreeOracleIndepAReachInit.initCase hF (envStepCase_of hR hX)
    (UBFreeOracleIndepAReachResume.fnResumeCase_of hSusp) envResumeCase
    (fun _ h => UBFreeOracleIndepAEnv.noDangling4_of_inv h)

/-- **(a), with `UBFreeOracleIndepAEnvFacts` filled**: `invOwn4_stmt` from `FnStepCase`, `ResumeF4Stmt` and
`UBFreeOracleIndepAAux`'s `auxReach_stmt`. `EnvReachFacts` is `UBFreeOracleIndepAEnvFacts`' `envReachFacts_of_reach`, and
`BuiltinExecKeeps` is `UBFreeOracleIndepAAux`'s `builtinExecKeeps_of_aux`. -/
theorem invOwn4_of_open (hF : FnStepCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hA : UBFreeOracleIndepAAux.auxReach_stmt) : invOwn4_stmt :=
  invOwn4_of_reach' hF hSusp UBFreeOracleIndepAEnvFacts.envReachFacts_of_reach
    (UBFreeOracleIndepAAux.builtinExecKeeps_of_aux hA)

/-- **(a) and (b), with `UBFreeOracleIndepAEnvFacts` filled**: `noDangling4_stmt` from the same hypotheses as
`invOwn4_of_open`. -/
theorem noDangling4_of_open (hF : FnStepCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hA : UBFreeOracleIndepAAux.auxReach_stmt) : noDangling4_stmt :=
  noDangling4_of_reach' hF hSusp UBFreeOracleIndepAEnvFacts.envReachFacts_of_reach
    (UBFreeOracleIndepAAux.builtinExecKeeps_of_aux hA)

/-- **(a), with `UBFreeOracleIndepAFnStep` filled**: `invOwn4_stmt` from `UBFreeOracleIndepAFnStep`'s two named cases, `ResumeF4Stmt`
and `auxReach_stmt`. -/
theorem invOwn4_of_aux (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hR : UBFreeOracleIndepAFnStep.RetOwnCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hA : UBFreeOracleIndepAAux.auxReach_stmt) : invOwn4_stmt :=
  invOwn4_of_open (UBFreeOracleIndepAFnStep.fnStep_case_of hA hBC hR) hSusp hA

/-- **(a) and (b), with `UBFreeOracleIndepAFnStep` filled**: `noDangling4_stmt` from the same hypotheses as
`invOwn4_of_aux`. -/
theorem noDangling4_of_aux (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hR : UBFreeOracleIndepAFnStep.RetOwnCase)
    (hSusp : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hA : UBFreeOracleIndepAAux.auxReach_stmt) : noDangling4_stmt :=
  noDangling4_of_open (UBFreeOracleIndepAFnStep.fnStep_case_of hA hBC hR) hSusp hA

/-- **`UBFreeOracleIndepAAux`'s bundle with `UBFreeOracleIndepAStack` filled**: `auxReach_stmt` from its two `GlobOk` cases. -/
theorem auxReach_of_glob (hGS : UBFreeOracleIndepAAux.GlobStartCase)
    (hGT : UBFreeOracleIndepAAux.GlobStepCase) : UBFreeOracleIndepAAux.auxReach_stmt :=
  UBFreeOracleIndepAAux.auxReach_of_cases
    (UBFreeOracleIndepAAux.resumeCopiesCase_of UBFreeOracleIndepAStack.resumeF4_of_reach) hGS hGT

/-- **(a), with `UBFreeOracleIndepAStack` filled**: `invOwn4_stmt` from `UBFreeOracleIndepAFnStep`'s two named cases and `UBFreeOracleIndepAAux`'s two
`GlobOk` cases. -/
theorem invOwn4_of_glob (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hR : UBFreeOracleIndepAFnStep.RetOwnCase) (hGS : UBFreeOracleIndepAAux.GlobStartCase)
    (hGT : UBFreeOracleIndepAAux.GlobStepCase) : invOwn4_stmt :=
  invOwn4_of_aux hBC hR UBFreeOracleIndepAStack.resumeF4_of_reach (auxReach_of_glob hGS hGT)

/-- **(a) and (b), with `UBFreeOracleIndepAStack` filled**: `noDangling4_stmt` from the same hypotheses as
`invOwn4_of_glob`. -/
theorem noDangling4_of_glob (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hR : UBFreeOracleIndepAFnStep.RetOwnCase) (hGS : UBFreeOracleIndepAAux.GlobStartCase)
    (hGT : UBFreeOracleIndepAAux.GlobStepCase) : noDangling4_stmt :=
  noDangling4_of_aux hBC hR UBFreeOracleIndepAStack.resumeF4_of_reach (auxReach_of_glob hGS hGT)

end Equiv.Whole.UBFreeOracleIndepAReachClose
