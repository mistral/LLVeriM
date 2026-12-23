import Equiv.Whole.ArgvStrAvoidReached
import Equiv.Whole.ArgvStrLowDone

/-!
# The L side of the `argv` lock, closed

The rule-6 item is an instance of `strLinkL_of_open`'s conclusion at `oracleOf6` itself under a real
`AvCtx`, with no hypothesis left.

* `strLinkLStmt : StrLinkLStmt` is `strLinkL_of_open strLowStmt strShape_reach`:
  `ArgvStrLowDone.strLowStmt` and `ArgvStrShape.strShape_reach` are proved, so the assembled L side
  has no premise.
* `strLinkL_mainargs_closed`: `ArgvStrAvoidReached.strLinkL_mainargs` with its `hLow` discharged
  by `strLowStmt`, on `mainargs.ll` at the real oracle `oracleOf6 mainargsP mainargsM "todo"`: the
  run reaches a configuration (`reach_mainargs`), and in a real `StrCtx` and a real `AvCtx` every
  reached configuration has `StrLockL` and the invariant `StrAvAt`.

The mutations are `ArgvStrAvoidReached`'s: `not_strLockV_argvstore` (`StrLockV` fails at a reached
`store`) and `not_strLow_zero` (at `Orc.zero`, the low statement fails at the start), and
`ArgvStrAvoidAssemblyExamples.not_strRegs_argvload`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.ArgvStrAvoidClosed

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrAvoidReached (strLinkL_mainargs reach_mainargs)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)

/-- **The L side, with no premise**: every case of `strLinkL_of` is proved, and so are its F5
(`strLowStmt`) and F8 (`strShape_reach`) inputs. -/
theorem strLinkLStmt : StrLinkLStmt := strLinkL_of_open strLowStmt strShape_reach

/-- **Rule 6, closed instance**: on `mainargs.ll` at the real
`oracleOf6 mainargsP mainargsM "todo"`, with no hypothesis, the run reaches a configuration, and in
a real `StrCtx` and `AvCtx` every reached configuration has `StrLockL` and `StrAvAt`. -/
theorem strLinkL_mainargs_closed :
    (∃ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x) ∧
    ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
      AvCtx mainargsM 0 (oracleOf6 mainargsP mainargsM "todo") s1.mem.blocks.size ∧
      ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
        StrLockL mainargsM s1.mem.blocks.size x ∧ StrAvAt mainargsM s1.mem.blocks.size x :=
  ⟨reach_mainargs, strLinkL_mainargs strLowStmt⟩

end Equiv.Whole.ArgvStrAvoidClosed
