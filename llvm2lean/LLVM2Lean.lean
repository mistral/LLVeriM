import FVM.Core
import FVM.Core.Order
import FVM.Core.Iter
import FVM.Core.IterMorph
import FVM.Core.Trace
import FVM.Core.Effects
import FVM.Core.Iteration
import FVM.Core.Logic
import FVM.Core.Machine
import FVM.Core.Choice
import FVM.Core.Memory
import FVM.Libraries.Concurrency.Graph
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.PoolLogic
import FVM.Libraries.Concurrency.PoolGraph
import FVM.Libraries.Memory.WeakModels
import FVM.Libraries.Memory.Races
import FVM.Libraries.Memory.Binding
import LLVM2Lean.IR.Basic
import LLVM2Lean.IR.Ops
import LLVM2Lean.IR.Outcome
import LLVM2Lean.IR.Value
import LLVM2Lean.IR.Syntax
import LLVM2Lean.IR.Memory
import LLVM2Lean.IR.Memory.Model
import LLVM2Lean.Frontend
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Sem
import LLVM2Lean.IR.Sem.EnvMarkLaws
import LLVM2Lean.IR.Spec
import LLVM2Lean.IR.Spec.MemModel
import LLVM2Lean.IR.Progress
import LLVM2Lean.IR.Refine
import LLVM2Lean.IR.Sound
import LLVM2Lean.IR.CallKept
import LLVM2Lean.IR.Concurrency
import LLVM2Lean.IR.Gpu
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Sjlj
import FVM.Core.Machine.Morph
import FVM.Core.Machine.StackLogic
import FVM.Core.Effects.Rets
import FVM.Core.Choice.Partial

/-!
# LLVM2Lean: a formal semantics of LLVM IR in Lean 4

The root of the library `LLVM2Lean`: `import LLVM2Lean` brings the semantics (`LLVM2Lean/IR/`), the
front end that reads `.ll` files (`LLVM2Lean/Frontend/`) and the layers and libraries of FVM they
are built on. The proof kits, the tests and the validations are libraries of their own, each with
its root.
-/

/-! The release of FVM this package is checked against. A workspace holds one FVM, which Lake picks
without a word when two packages require different releases, so a build under another FVM fails
here (FVM's `FVM.version`; CONTRIBUTING.md, "The `fvm` dependency"). -/
example : FVM.version = "0.6.0" := rfl
