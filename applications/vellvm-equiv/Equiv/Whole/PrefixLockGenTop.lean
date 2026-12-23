import Equiv.Whole.PrefixLockGenL4
import Equiv.Whole.PrefixLockGenLegEntry
import Equiv.Whole.PrefixLockGenInstrLeg
import Equiv.Whole.PrefixLockGenJumpLeg
import Equiv.Whole.PrefixLockGenRetLeg
import Equiv.Whole.PrefixLockGenLibLeg
import Equiv.Whole.PrefixLockGenCallLeg

/-!
# Lock layer: the top at `J`

`prefixLock_gen : prefixLock_gen_stmt`, proved from the six legs at `J` (entry, instr, jump, ret
and call: `-legs`/`-callleg`; lib) and the stop
case and `path_lock` of `PrefixLockGenL4.prefixLock_of_legs_gen`. The statement is in
`PrefixLockGen.lean`; its proof is here (same name,
`Equiv.Whole.PrefixLockGen.prefixLock_gen`), since the proof needs the leg files, which import
`PrefixLockGen`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenTop

open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.PrefixLockGen
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes

set_option autoImplicit false

/-- **The lock layer at `(Kp, J, Ctx)`**: `prefixLockK_stmt Kp` from an `ExactThread` for `J`,
the kept-bad stop case, the context lock, the walk and converse at `J`, and N5. -/
theorem _root_.Equiv.Whole.PrefixLockGen.prefixLock_gen : prefixLock_gen_stmt :=
  fun _Kp _J _Ctx hT hKB hCL hW hCv hN5 =>
  Equiv.Whole.PrefixLockGenL4.prefixLock_of_legs_gen hKB hCv
    (Equiv.Whole.PrefixLockGenLegEntry.leg_entry_gen hT)
    (Equiv.Whole.PrefixLockGenInstrLeg.leg_instr_gen hKB hCL hW hCv)
    (Equiv.Whole.PrefixLockGenJumpLeg.leg_jump_gen hT hCL)
    (Equiv.Whole.PrefixLockGenCallLeg.leg_call_gen hT hCL)
    (Equiv.Whole.PrefixLockGenRetLeg.leg_ret_gen hT hCL hN5)
    (Equiv.Whole.PrefixLockGenLibLeg.leg_lib_gen hT hKB hCL hW hCv)

end Equiv.Whole.PrefixLockGenTop
