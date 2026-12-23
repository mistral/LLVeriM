import Equiv.Whole.LibOkExactLockMain0
import Equiv.Whole.RelF4WalkLibPin
import Equiv.Whole.LibCallPin4
import Equiv.Whole.TermPin4

/-!
# `equiv_F4` at `LibOk'`, from the two library-call leaves

`LibOkExactLockMain0.equiv_F4'_of_leaves` needs `LibOkExactLockGlue.PinLeavesF4Stmt`. Here
`LibOkExactLockGlue.pinLeavesF4_of` builds it from its four families:

* `PinBlkWalk4`: `RelF4WalkLibPin.leafF4_pinBlkWalk4'` (closed);
* `PinCallDef4`: `LibOkExactLockGlue.leafF4_pinCallDef4` (closed);
* `PinTerm4`: `leafF4_pinTerm4` below, from `TermPin4.pinTerm4` at `inF4aL_of_inF4L` (closed);
* `PinLibCall4`: `LibCallPin4.leafPinLibCall4_of`, from `PinPutchar4` and `PinPuts4`.

So `equiv_F4'_of_libLeaves` states `equiv_F4'_stmt` with only `LeafF4 PinPutchar4` and
`LeafF4 PinPuts4` as hypotheses. Both are proved in `CallCurPin` (`leafPinPutchar4`, `leafPinPuts4`),
and the unconditional `equiv_F4'` is `LibOkExactF4Closed.equiv_F4'`, this theorem applied to them.
-/

namespace Equiv.Whole.LibOkExactF4Final

open Equiv.Whole.LibOkExactLockGlue (PinTerm4 LeafF4 PinLeavesF4Stmt pinLeavesF4_of leafF4_pinCallDef4)
open Equiv.Whole.LibCallPin4 (PinPutchar4 PinPuts4 leafPinLibCall4_of)

set_option autoImplicit false

/-- (iii) **`PinTerm4` at every F4 pair**: `TermPin4.pinTerm4`, at
`inF4aL_of_inF4L`. `CurOk` and `HeadF1` are not used. -/
theorem leafF4_pinTerm4 : LeafF4 PinTerm4 :=
  fun q ws m hC hD hL F genv o fL argsL _hOk w d cv cl _hH =>
    TermPin4.pinTerm4 q ws m hC hD (Equiv.Corr.inF4aL_of_inF4L hL) F genv o fL argsL w d cv cl

/-- **`PinLeavesF4Stmt` from the two library-call leaves**: the other three families are closed. -/
theorem pinLeavesF4_of_lib (hPc : LeafF4 PinPutchar4) (hPs : LeafF4 PinPuts4) : PinLeavesF4Stmt :=
  pinLeavesF4_of RelF4WalkLibPin.leafF4_pinBlkWalk4' leafF4_pinCallDef4
    (leafPinLibCall4_of hPc hPs) leafF4_pinTerm4

/-- **`equiv_F4` at `LibOk'`, from the two library-call leaves**: `equiv_F4'_of_leaves` at
`pinLeavesF4_of_lib`. The only open inputs are `LeafF4 PinPutchar4` and `LeafF4 PinPuts4`. -/
theorem equiv_F4'_of_libLeaves (hPc : LeafF4 PinPutchar4) (hPs : LeafF4 PinPuts4) :
    Equiv.Whole.LibOkExactF4.equiv_F4'_stmt :=
  LibOkExactLockMain0.equiv_F4'_of_leaves (pinLeavesF4_of_lib hPc hPs)

end Equiv.Whole.LibOkExactF4Final
