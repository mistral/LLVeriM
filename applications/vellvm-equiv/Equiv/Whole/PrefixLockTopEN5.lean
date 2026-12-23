import Equiv.Whole.PrefixLockTopE
import Equiv.Whole.PrefixLockRetResume

/-!
# `prefixLockE_stmt` over `hio` alone (N5 discharged)

The E-track top `PrefixLockTopE.prefixLockE_of_io` with its N5 premise closed by
`PrefixLockRetResume.retResumeN5` (n5spec). The only open hypothesis left is
`hio : libIoTop_stmt`.
-/

namespace Equiv.Whole.PrefixLockTopEN5

/-- **`prefixLockE_stmt` from `libIoTop_stmt` alone**: `prefixLockE_of_io` with
`hN5 := retResumeN5` (n5spec). -/
theorem prefixLockE_of_io' (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt) :
    Equiv.Whole.UBFreeF4AllocEndVecE.prefixLockE_stmt :=
  Equiv.Whole.PrefixLockTopE.prefixLockE_of_io hio
    (fun _ _ _ hs F => Equiv.Whole.PrefixLockRetResume.retResumeN5 hs F)

end Equiv.Whole.PrefixLockTopEN5
