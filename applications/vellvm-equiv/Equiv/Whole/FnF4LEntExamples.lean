import Equiv.Whole.FnF4LEnt
import Equiv.Whole.FnF4Examples
import Equiv.Differences.MemKit

/-!
# Rule 6 for `lent_F4`

On `stage0/fidelity/recurse.ll`'s `@f` (`define i32 @f(i32 %n)`, index 0):

* **Instance** (`lent_recurse`): at every oracle, `initModule recurseM` returns quietly to a start
  state `sL` (`lent_F4`), and at `Orc.zero` the call `@f(i32 3)` through `runL … (pure argsL3)`
  (`runL_pure`) returns `i32 3` (`runL_recurse_f3_zero`, kernel evaluation of the same run).
* **Mutation** (the arguments reach the call): `runAt` of `@f(i32 4)` at `Orc.zero` returns `i32 4`
  (`run_recurse_f4_zero`), so it does not return `i32 3` (`not_run_recurse_f4_3`): the start state
  of `lent_F4` does not fix the result; the call's arguments do.
-/

namespace Equiv.Whole.FnF4LEntExamples

open LLVM2Lean.IR FVM
open Equiv.Whole.FnF4 Equiv.Whole.FnF4LEnt Equiv.Whole.FnF4Examples Equiv.Whole.ExamplesRunF1

set_option autoImplicit false

/-- **Instance**: `recurse.ll`'s `initModule` returns quietly at every oracle. -/
theorem lent_recurse (o : Orc) :
    ∃ sL : St, (haveI : Who := Who.main; (initModule recurseM : M Unit)).run o { mem := Mem.empty } =
        .ret [] (.ok (), sL) ∧
      sL.atexit.handlers = [] ∧ sL.active = [] ∧ sL.acts = [] ∧ sL.accessFree = true ∧
      Equiv.Ops.MemInvInitMain.NoStack sL.mem :=
  lent_F4 recurseP recurseM inF4_recurse corrP_recurse o

/-- **Instance**: `runL` with pure arguments `[i32 3]` is `runAt`, which returns `i32 3`. -/
theorem runL_recurse_f3_zero :
    ∃ evs st, Equiv.Whole.runL recurseM 0 (pure argsL3) Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 3#32))), st) := by
  rw [runL_pure]; exact run_recurse_f3_zero

set_option maxRecDepth 100000 in
/-- `runAt` of `@f(i32 4)` at `Orc.zero` returns `i32 4` (kernel). -/
theorem run_recurse_f4_zero :
    ∃ evs st, runAt {} recurseM 0 [.int 32 (.val 4#32)] Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 4#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Mutation**: `@f(i32 4)` does not return `i32 3`. -/
theorem not_run_recurse_f4_3 :
    ¬ ∃ evs st, runAt {} recurseM 0 [.int 32 (.val 4#32)] Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 3#32))), st) := by
  rintro ⟨evs, st, h⟩
  obtain ⟨evs', st', h'⟩ := run_recurse_f4_zero
  rw [h] at h'
  injection h' with _ h'
  injection h' with h'
  injection h' with h'
  injection h' with h'
  injection h' with _ h'
  injection h' with h'
  revert h'; decide

end Equiv.Whole.FnF4LEntExamples
