import Equiv.Whole.PrefixLockTop
import Equiv.Whole.PrefixLockWalk1Wire
import Equiv.Whole.PrefixLockRetResume

/-!
# The closing assembly

`PrefixLockTop.prefixLock_of_open3` has three open premises: `WalkOk4X1`, `WalkLib4X1` and leg R's
N5 premise `RetResumeN5`. This file discharges the first two with the single-step converse wrappers
(`PrefixLockWalk1Wire.walkOk4X1` = `walk_ok4_exact1`, `walkLib4X1` =
`walk_step4_lib_exact1`), so

* `prefixLock_of_N5`: `prefixLock_stmt` from `RetResumeN5` alone (standard axioms only), and
* `prefixLock`: `prefixLock_stmt`, unconditionally, at `retResumeN5` (standard axioms
  only), and
* `runHypF4_of_ubfree` / `equiv_F4_of_ubfree`: `UBFreePrefixLockF4`'s proved reductions
  (`runHypF4_of_ubfree_of_prefixLock`, `equiv_F4_of_ubfree_of_prefixLock`) at `prefixLock`.

No statement changes.
-/

namespace Equiv.Whole.PrefixLockClose

open Equiv.Whole.UBFreePrefixLockF4 (prefixLock_stmt)

/-- **`prefixLock_stmt`** with walk1 wired: the only open premise is leg R's N5 premise. -/
theorem prefixLock_of_N5
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLock_stmt :=
  Equiv.Whole.PrefixLockTop.prefixLock_of_open3 Equiv.Whole.PrefixLockWalk1Wire.walkOk4X1At
    Equiv.Whole.PrefixLockWalk1Wire.walkLib4X1Os hN5

/-- **The prefix lock**: `prefixLock_stmt` with walk1 wired
and N5 from `PrefixLockRetResume.retResumeN5`. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem prefixLock : prefixLock_stmt :=
  prefixLock_of_N5 fun _ _ _ hs F => Equiv.Whole.PrefixLockRetResume.retResumeN5 hs F

/-- **`RunHypF4` from `UBFree`** (`runHypF4_of_ubfree_stmt`), at the prefix lock.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem runHypF4_of_ubfree : Equiv.Whole.UBFreeF4.runHypF4_of_ubfree_stmt :=
  Equiv.Whole.UBFreePrefixLockF4.runHypF4_of_ubfree_of_prefixLock prefixLock

/-- **F4 equivalence from `UBFree`** (`equiv_F4_of_ubfree_stmt`), at the prefix lock.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_of_ubfree : Equiv.Whole.UBFreeF4.equiv_F4_of_ubfree_stmt :=
  Equiv.Whole.UBFreePrefixLockF4.equiv_F4_of_ubfree_of_prefixLock prefixLock

end Equiv.Whole.PrefixLockClose
