import LLVM2Lean.IR.Sem.State
import LLVM2Lean.IR.Sem.Access
import LLVM2Lean.IR.Sem.HeapClass
import LLVM2Lean.IR.Sem.Sys.Gate
import LLVM2Lean.IR.Sem.Effect
import LLVM2Lean.IR.Sem.Resolve
import LLVM2Lean.IR.Sem.Gep
import LLVM2Lean.IR.Sem.Operand
import LLVM2Lean.IR.Sem.Float
import LLVM2Lean.IR.Sem.Atomic
import LLVM2Lean.IR.Sem.Inst
import LLVM2Lean.IR.Sem.Eh
import LLVM2Lean.IR.Sem.VaList
import LLVM2Lean.IR.Sem.Intrinsic
import LLVM2Lean.IR.Sem.Frame
import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Sem.Env
import LLVM2Lean.IR.Sem.Run
import LLVM2Lean.IR.Sem.Libc
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Sem.Sys.Posix
import LLVM2Lean.IR.Sem.Sys.Replay

/-!
# The semantics of the LLVM instance

The state and its monad (`Sem/State`), the heap interface (`Sem/Access`, `Sem/HeapClass`), the OS
entries' main-thread gate (`Sem/Sys/Gate`) and a thread's place in a GPU launch (`Sem/GpuCtx`), the instruction semantics, frames, built-ins and
environment frames, the initialisation and the executable driver (`Sem/Exec`), and the instance of
FVM's OS library with the start state (`Sem/Sys/Ops`, `Sem/Sys/Start`), the POSIX entry
(`Sem/Sys/Posix`) and a recorded run's format with the numbers that draw its answers
(`Sem/Sys/Replay`). Two modules are
imported on their own: `Sem/RunSimp`, the runs of the state primitives, whose `@[simp]` lemmas
would otherwise join every importer's simp set, and `Sem/Harness`, a run at fixed oracles for
tests and `#guard` checks.
-/
