import FVM.Core
import SvComp.Overflow
import SvComp.Adapter
import SvComp.NoHeap
import SvComp.EnvKeeps
import SvComp.BigStep
import SvComp.Termination
import SvComp.BigStepTotal
import SvComp.Logic
import SvComp.Externals
import SvComp.OverflowLogic
import SvComp.TotalRules
import SvComp.InitGlobals
import SvComp.Check
import SvComp.Canonical

/-!
# SvComp: SV-COMP property adapters and proof libraries on LLVM2Lean

The root of the library `SvComp`: `import SvComp` brings the SV-COMP property definitions
(`unreach-call`, `valid-memsafety`, `no-overflow`, `termination`), the admission checker, the
big-step and ownership proof rules, and the canonical properties (`SvComp.Canonical`). The
tests live in `SvComp.Tests`.
-/

/-! The release of FVM this package is checked against, matching the `llvm2lean` release it
requires (FVM's `FVM.version`; `CONTRIBUTING.md`). -/
example : FVM.version = "0.6.0" := rfl
