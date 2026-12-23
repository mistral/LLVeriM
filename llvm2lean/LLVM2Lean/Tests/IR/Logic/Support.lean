import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef

/-!
# Support for the program-logic tests

The library provides what a proof about a concrete program needs: `ll_def` and `ll_module%`
(`LLVM2Lean/Frontend/LLDef.lean`), `EF` and `ET` (`LLVM2Lean/IR/Spec/Call.lean`), and `vcs_eq n`
(`LLVM2Lean/IR/Spec/Tactic.lean`), which checks the number of VCs. This module gathers them for the
tests.
-/

namespace LLVM2Lean.Tests.IR.Logic
open FVM

end LLVM2Lean.Tests.IR.Logic
