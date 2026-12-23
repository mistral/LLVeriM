import Equiv.Whole.UBFreeOracleIndepAStepAlloc
import Equiv.Whole.FnF4PtrLocalExamples

/-!
# Rule 6 for `StepSimAOn .alloc`

The piece's kind premise `stepKind m x.1 = .alloc` holds at `@main`'s first instruction of a
corpus program and fails at the next one. In `fn_call_ptr_local.ll` (`FnF4PtrLocalExamples.localM`),
`@main` (function 2) starts with `%p = alloca i32`, so its frame at instruction 0 is of kind
`.alloc` (`kind_alloca_local`); at instruction 1 (`store i32 5, ptr %p`) it is not
(`kind_store_local`, a `.mem` step).

The states `mainAt pc` are built by hand (empty environment, empty stack), not shown reached.
That does not weaken the pair: `stepKind` reads only a frame's `fn`/`blk`/`pc` (and, at an
environment frame, its declaration and `exit`), so a reached frame at the same position has the
same kind. The environment arm's classifier instances on a corpus program (`free_start.ll`'s
acting `malloc`/`free` frames are `.alloc`; the same frames in exit processing are `.call`) are
`UBFreeOracleIndepAStepKindExamples.env_malloc` / `env_free` / `env_exit`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepAllocExamples
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-- `@main`'s frame of `fn_call_ptr_local.ll` at entry block, instruction `pc`. -/
def mainAt (pc : Nat) : MState CallTarget CallFrame Ret :=
  .exec (.fn { fn := 2, blk := 0, pc, env := #[] }) []

/-- Instance: the `alloca` of `@main` is a step of kind `.alloc`. -/
theorem kind_alloca_local : stepKind Equiv.Whole.FnF4PtrLocalExamples.localM (mainAt 0) = .alloc := by
  decide +kernel

/-- Mutation: the next instruction (a `store`) is not of kind `.alloc`. -/
theorem kind_store_local : stepKind Equiv.Whole.FnF4PtrLocalExamples.localM (mainAt 1) = .mem := by
  decide +kernel

end Equiv.Whole.UBFreeOracleIndepAStepAllocExamples
