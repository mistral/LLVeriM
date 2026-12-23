import Equiv.Whole.ArgvStrLowStart
import Equiv.Whole.ArgvStrLowKeep
import Equiv.Whole.ArgvStrLowNewAlloca

/-!
# The argv string lock, up to the rest arm

`StrLowStmt` (the argv string lock: `StrLow sb` at every `ReachL` configuration of the
`"todo"` run, under `StrLockV` at every one) from its three pieces (`strLowStmt_of`):

* (a) `strLowStart : StrLowStartStmt` (`ArgvStrLowStart`);
* (b) `Keep.strKeepStmt : StrKeepStmt` (`ArgvStrLowKeep`);
* (c) `strNewStmt_of_rest hR : StrNewStmt` (`ArgvStrLowNewAlloca`), whose alloca and
  malloc arms are proved (`newLowAlloca`, `newLowMalloc`) and whose rest arm is
  `NewLowRestStmt` (its environment class is `size_machineT_env_rest`).

`strLowStmt_of_rest` is the whole of the argv string lock with `NewLowRestStmt` as its only
hypothesis. Given `newLowRest : NewLowRestStmt`, define
`strLowStmt : StrLowStmt := strLowStmt_of_rest newLowRest`.

See `ArgvStrLowCloseExamples.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq

/-- **F5 from the rest arm**: `StrLowStmt` with `NewLowRestStmt` as the only hypothesis. -/
theorem strLowStmt_of_rest (hR : NewLowRestStmt) : StrLowStmt :=
  strLowStmt_of strLowStart Keep.strKeepStmt (strNewStmt_of_rest hR)

end Equiv.Whole.ArgvStrEq
