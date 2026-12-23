import Equiv.Whole.PrefixLockInstrLeg
import Equiv.Whole.PrefixLockJumpLegL4
import Equiv.Whole.PrefixLockWalk1
import Equiv.Whole.PrefixLockLegEntry
import Equiv.Whole.PrefixLockLibLeg
import Equiv.Whole.PrefixLockCallLegL4
import Equiv.Whole.PrefixLockLibIoLeg
import Equiv.Whole.PrefixLockRetLeg
import Equiv.Whole.UBFreeF4ConverseStmt

/-!
# The top, with the legs plugged in

`PrefixLockL4.prefixLock_of_legs'` with legs I (`PrefixLockInstrLeg.leg_instr`) and J
(`PrefixLockJumpLegL4.leg_jump`) discharged. What remains open, as named premises:
`converse4_stmt`, `walkStep4X1Os_stmt` (walk1), and legs E, C, R, L.
`prefixLock_of_landed` plugs in E (`PrefixLockLegEntry.leg_entry`),
L's intr half (`PrefixLockLibLeg.leg_lib`) and walk1 (`PrefixLockWalk1.walkStep4X1Os`).
Its open premises are `converse4_stmt`, walk1's `WalkOk4X1At`/`WalkLib4X1Os`, legs C and R, and L's io
half `leg_lib_io_stmt`.
`prefixLock_of_landedC` also plugs in leg C (`PrefixLockCallLegL4.leg_call`); its open premises
are `converse4_stmt`, `WalkOk4X1At`/`WalkLib4X1Os`, leg R and `leg_lib_io_stmt`.
`prefixLock_of_landedL` also plugs in L's io half (`PrefixLockLibIoLeg.leg_lib_io`); its open
premises are `converse4_stmt`, `WalkOk4X1At`/`WalkLib4X1Os` and leg R. `prefixLock_of_landedR` states the
same with leg R (`PrefixLockRetLeg.leg_ret`) plugged in, so leg R's open premise is its
named N5 premise `RetResumeN5`. `prefixLock_of_open3` also discharges `converse4_stmt` with
`UBFreeF4Converse4.converse4`; its open premises are `WalkOk4X1At`, `WalkLib4X1Os` and `RetResumeN5`.
walk1's premises are on `MidBlockF4Os` (`walkStep4X1Os_stmt`,
`WalkOk4X1At`, `WalkLib4X1Os`), the form `R_F4X` carries.
Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockTop

open Equiv.Whole.PrefixLockL4
open Equiv.Whole.UBFreePrefixLockF4 (prefixLock_stmt)
open Equiv.Whole.UBFreeF4Converse4 (converse4_stmt)

/-- **`prefixLock_stmt`** from `converse4_stmt`, walk1 and the four open legs. -/
theorem prefixLock_of_open (hCv : converse4_stmt)
    (hW : Equiv.Whole.PrefixLockInstrLeg.walkStep4X1Os_stmt) (hE : leg_entry_stmt)
    (hC : leg_call_stmt) (hR : leg_ret_stmt) (hL : leg_lib_stmt) : prefixLock_stmt :=
  prefixLock_of_legs' hCv hE (Equiv.Whole.PrefixLockInstrLeg.leg_instr hW hCv)
    Equiv.Whole.PrefixLockJumpLegL4.leg_jump hC hR hL

/-- **`prefixLock_stmt`** with legs I, J, E, L (intr half) and walk1's dispatch landed. Open:
`converse4_stmt`, `WalkOk4X1At`, `WalkLib4X1Os`, legs C and R, and L's io half. -/
theorem prefixLock_of_landed (hCv : converse4_stmt)
    (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At) (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os)
    (hC : leg_call_stmt) (hR : leg_ret_stmt)
    (hIO : Equiv.Whole.PrefixLockLibLeg.leg_lib_io_stmt) : prefixLock_stmt :=
  have hW := Equiv.Whole.PrefixLockWalk1.walkStep4X1Os hOk hLibW
  prefixLock_of_open hCv hW Equiv.Whole.PrefixLockLegEntry.leg_entry hC hR
    (Equiv.Whole.PrefixLockLibLeg.leg_lib hW hCv hIO)

/-- **`prefixLock_stmt`** with leg C (`PrefixLockCallLegL4.leg_call`) as well. Open:
`converse4_stmt`, `WalkOk4X1At`, `WalkLib4X1Os`, leg R and L's io half. -/
theorem prefixLock_of_landedC (hCv : converse4_stmt)
    (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At) (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os)
    (hR : leg_ret_stmt) (hIO : Equiv.Whole.PrefixLockLibLeg.leg_lib_io_stmt) : prefixLock_stmt :=
  prefixLock_of_landed hCv hOk hLibW Equiv.Whole.PrefixLockCallLegL4.leg_call hR hIO

/-- **`prefixLock_stmt`** with L's io half (`PrefixLockLibIoLeg.leg_lib_io`) as well.
Open: `converse4_stmt`, `WalkOk4X1At`, `WalkLib4X1Os` and leg R. -/
theorem prefixLock_of_landedL (hCv : converse4_stmt)
    (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At) (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os)
    (hR : leg_ret_stmt) : prefixLock_stmt :=
  prefixLock_of_landedC hCv hOk hLibW hR (Equiv.Whole.PrefixLockLibIoLeg.leg_lib_io hCv)

/-- **`prefixLock_stmt`** with leg R (`PrefixLockRetLeg.leg_ret`) plugged in too. Open:
`converse4_stmt`, `WalkOk4X1At`, `WalkLib4X1Os` and leg R's N5 premise `RetResumeN5`. -/
theorem prefixLock_of_landedR (hCv : converse4_stmt)
    (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At) (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLock_stmt :=
  prefixLock_of_landedL hCv hOk hLibW (Equiv.Whole.PrefixLockRetLeg.leg_ret hN5)

/-- **`prefixLock_stmt`** with `converse4_stmt` discharged by `UBFreeF4Converse4.converse4`
as well. Open: `WalkOk4X1At`, `WalkLib4X1Os` and leg R's N5 premise `RetResumeN5`. -/
theorem prefixLock_of_open3
    (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At) (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLock_stmt :=
  prefixLock_of_landedR Equiv.Whole.UBFreeF4Converse4.converse4 hOk hLibW hN5

end Equiv.Whole.PrefixLockTop
