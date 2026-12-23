import Equiv.Whole.LibOkExactF4FinalExamples
import Equiv.Whole.CallCurPin

/-!
# `equiv_F4` at `LibOk'`, unconditional

`LibOkExactF4Final.equiv_F4'_of_libLeaves` at the two library-call leaves
`CallCurPin.leafPinPutchar4` and `CallCurPin.leafPinPuts4`. Every
leaf of `LibOkExactLockGlue.PinLeavesF4Stmt` is proved, so `equiv_F4'` has no hypothesis.

Rule 6 (`LibOkExactF4ClosedExamples`): `putchar_lockMain0F4'_closed` is the putchar.ll/`o2` instance
of the lock, the term `LibOkExactLockMain0Examples.putchar_lockMain0F4' pinLeavesF4`, so it is
unconditional. The mutation `not_curOk_putchar_oC` refutes the closure premise `CurOk` of the
instance's relation (`lockF4'_pinF4`'s `hOk`) at `oC`, at the reached third `putchar` call.
Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibOkExactF4Closed

set_option autoImplicit false

/-- **`PinLeavesF4Stmt`, proved**: every pinned leaf family at every F4 pair. -/
theorem pinLeavesF4 : LibOkExactLockGlue.PinLeavesF4Stmt :=
  LibOkExactF4Final.pinLeavesF4_of_lib CallCurPin.leafPinPutchar4 CallCurPin.leafPinPuts4

/-- **`equiv_F4` at `LibOk'`** (`LibOkExactF4.equiv_F4'_stmt`), unconditional.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4' : Equiv.Whole.LibOkExactF4.equiv_F4'_stmt :=
  LibOkExactF4Final.equiv_F4'_of_libLeaves CallCurPin.leafPinPutchar4 CallCurPin.leafPinPuts4

end Equiv.Whole.LibOkExactF4Closed
