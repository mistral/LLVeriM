import Equiv.Whole.ArgvStrLowClose
import Equiv.Whole.ArgvStrLowCloseExamples
import Equiv.Whole.ArgvStrLowNewRestDone

/-!
# F5 proved

`strLowStmt : StrLowStmt` is `strLowStmt_of_rest` applied to
the `newLowRest : NewLowRestStmt`. F5 of the
argv string lock then has no hypothesis: `StrLow sb` holds at every `ReachL` configuration of the
`"todo"` run, under `StrLockV` at every one.

Consumers: `ArgvStrSimTopLeaves.equiv_F6F_noArgc_of_leaves` drops its
`hR : NewLowRestStmt` binder and takes `strLowStmt` for `StrLowStmt`.

**Rule 6** (`strLow_mainargs_closed`): `CloseEx.strLow_mainargs newLowRest`, the instance on
`mainargs.ll` at the real `oracleOf6 mainargsP mainargsM "todo"` with no hypothesis left. It says
that the run reaches a configuration, and that `StrLow s1.mem.blocks.size` holds at every reached
configuration in the real `StrCtx`. The mutation is `CloseEx.not_lockV_alloca_high`:
at a high `alloca` answer, `StrLockV` fails on a reached frame and `StrLow 3` fails later).

Standard axioms only.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq

/-- **F5**, with no hypothesis. -/
theorem strLowStmt : StrLowStmt := strLowStmt_of_rest newLowRest

open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM)

/-- **Rule 6, closed instance**: F5's conclusion on `mainargs.ll` at the real oracle, with no
hypothesis. -/
theorem strLow_mainargs_closed :
    (∃ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x) ∧
    ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
      ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
        StrLow s1.mem.blocks.size x.2.mem :=
  CloseEx.strLow_mainargs newLowRest

end Equiv.Whole.ArgvStrEq
