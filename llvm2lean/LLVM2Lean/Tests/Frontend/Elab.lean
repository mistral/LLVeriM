import LLVM2Lean.Tests.Frontend.Elab.Basic
import LLVM2Lean.Tests.Frontend.Elab.Checker
import LLVM2Lean.Tests.Frontend.Elab.Fold
import LLVM2Lean.Tests.Frontend.Elab.ProofMode
import LLVM2Lean.Tests.Frontend.Elab.Link
import LLVM2Lean.Tests.Frontend.Elab.FloatInst
import LLVM2Lean.Tests.Frontend.Elab.Contract
import LLVM2Lean.Tests.Frontend.Elab.Atomic
import LLVM2Lean.Tests.Frontend.Elab.AddrSpace
import LLVM2Lean.Tests.Frontend.Elab.Gpu
import LLVM2Lean.Tests.Frontend.Elab.Intrinsics
import LLVM2Lean.Tests.Frontend.Elab.Exact

/-!
# Tests of the elaborator

`LLVM2Lean/Tests/Frontend/Elab/Basic.lean`: `#guard`s on small modules. `LLVM2Lean/Tests/Frontend/Elab/Checker.lean`:
the rejections that match LLVM's parser and verifier, and the valid IR they must not reject.
`LLVM2Lean/Tests/Frontend/Elab/Fold.lean`: the parse-time folds of constant expressions, against
`llvm-as | llvm-dis`. `LLVM2Lean/Tests/Frontend/Elab/ProofMode.lean`: `Options.requireTarget`, the
triples, and call-site `noalias`. `LLVM2Lean/Tests/Frontend/Elab/FloatInst.lean`: the floating-point
instructions, flags and `nofpclass`, accepted and rejected. `LLVM2Lean/Tests/Frontend/Elab/Contract.lean`:
the contractions `contract` records. `LLVM2Lean/Tests/Frontend/Elab/AddrSpace.lean`:
address spaces, the `nvptx64` target under `Options.gpu`, and runs of the elaborated modules.
`LLVM2Lean/Tests/Frontend/Elab/Gpu.lean`: the GPU constructs (kernels, GPU intrinsics, `convergent`, the
globals the launch gives), accepted and rejected.
`LLVM2Lean/Tests/Frontend/Elab/Exact.lean`: the valid IR rejected where the semantics cannot be exact
(`!absolute_symbol`, `singlethread` accesses in a module that may run threads, definitions of C
library built-ins, a module without a data layout whose meaning depends on it).
`LLVM2Lean/Tests/Frontend/Elab/Intrinsics.lean`: intrinsic names, their overload suffixes against the
call's and the declaration's types.
`LLVM2Lean/Tests/Frontend/Elab/Run.lean` is the corpus driver (a function the `ll-elab` executable runs,
not a test module): `lake exe ll-elab [--per-function] F.ll …`.
-/
