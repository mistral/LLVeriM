import Equiv.Whole.UBFreePrefixLockF4E
import Equiv.Whole.PrefixLockLibIoHead
import Equiv.Whole.PrefixLockLibBodyRet

/-!
# hio's named hypotheses, discharged

`libIoTop_of` takes hio's three parts as named hypotheses. Here they are discharged by the
n5spec lemmas: B by `libIo_head` itself (`LibIoHead` is its statement), A by `libBody_ret_noAid` and A′
by `libBody_top`. The E-track end-to-end theorems then carry no hio premise.
-/

namespace Equiv.Whole.UBFreePrefixLockF4EIo

open Equiv.Whole.UBFreeF4VecPadOnly (LibIoHead LibBodyRetNoAid LibBodyTop libIoTop_stmt libIoTop_of)

/-- **Part B**: `LibIoHead` is `libIo_head`'s statement, so it is `libIo_head`. -/
theorem libIoHead : LibIoHead := @Equiv.Whole.PrefixLockLibIoHead.libIo_head

/-- **Part A**: `libBody_ret_noAid`. -/
theorem libBodyRetNoAid : LibBodyRetNoAid :=
  @Equiv.Whole.PrefixLockLibBodyRet.libBody_ret_noAid

/-- **Part A′**: `libBody_top`. -/
theorem libBodyTop : LibBodyTop :=
  @Equiv.Whole.PrefixLockLibBodyRet.libBody_top

/-- `libIoTop_stmt`, with no premise. -/
theorem libIoTop : libIoTop_stmt := libIoTop_of libIoHead libBodyRetNoAid libBodyTop

/-- **The E-track end to end**: `equiv_F4E_of_ubfree_stmt`, with no hio premise.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4E_of_ubfree : Equiv.Whole.UBFreeF4AllocEndVecE.equiv_F4E_of_ubfree_stmt :=
  Equiv.Whole.UBFreePrefixLockF4E.equiv_F4E_of_ubfree_of_parts libIoHead libBodyRetNoAid libBodyTop

/-- The original corollary (`Kept`), with no hio premise.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_of_ubfree : Equiv.Whole.UBFreeF4.equiv_F4_of_ubfree_stmt :=
  Equiv.Whole.UBFreePrefixLockF4E.equiv_F4_of_ubfree_of_parts libIoHead libBodyRetNoAid libBodyTop

end Equiv.Whole.UBFreePrefixLockF4EIo
