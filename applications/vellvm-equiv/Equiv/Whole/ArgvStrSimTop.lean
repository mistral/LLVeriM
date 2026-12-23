import Equiv.Whole.ArgvStrSimAsm
import Equiv.Whole.ArgvStrSimProof
import Equiv.Whole.ArgvStrEntry
import Equiv.Whole.ArgvStrLowStart
import Equiv.Whole.GlueF6FullParts

/-!
# `equiv_F6F_noArgc_stmt`

`GlueF6FullNoArgc.equiv_F6F_noArgc_stmt` is the full-F6 headline without `ArgcFileOk`, i.e. on
**any** `FileOk` name. Its chain is already proved piece by piece:

* `GlueF6FullNoArgc.noArgc_of_indep : equiv_F6F_stmt → ArgvFileIndep6 → equiv_F6F_noArgc_stmt`,
  applied at `GlueF6FullParts.equiv_F6F`;
* `ArgvStrSim.argvFileIndep6_of_obsStrEq : ObsStrEqStmt → ArgvFileIndep6`;
* `ArgvStrSimProof.obsStrEq_of : StepStrSimStmt → EntryStrStmt → ObsStrEqStmt`;
* `ArgvStrEntry.entryStrStmt : EntryStrStmt`;
* `ArgvStrSimAsm.stepStrSim_of_rows hV hLow : StepStrSimStmt`, with `memStrOf` for its memory
  piece, and `CallCase` closed.

This file composes them, so the headline's assumptions are the binder list of one theorem. Nothing
is restated: every binder is a `Prop` defined elsewhere, unchanged.

## The open binders

* `StrLinkVStmt` (`ArgvStrLock`): ChainF6 plus `strLinkV_of_chain`.
* `StrLowStmt` (`ArgvStrLock`): F5.

In the corollary `equiv_F6F_noArgc_of_rows'`, `StrLowStmt` is replaced by its pieces
(`ArgvStrLow.strLowStmt_of`): `StrLowStartStmt` is discharged by `ArgvStrLowStart.strLowStart`
and `StrKeepStmt` (b) and `StrNewStmt` (c) stay
binders.

## Rule 6

`ArgvStrSimTopExamples` instantiates the headline's conclusion with the pieces as named hypotheses:
`noArgc_mainargs_x` (on `mainargs.ll` at the name `"x"`, which `not_argcFileOk_mainargs_x` puts
outside `equiv_F6F_stmt`: LLVM2Lean's run at `oracleOf6` agrees with Vellvm's `i32 1`, with every
other premise discharged, `RunHypF6` by `runHypF6_mainargs`), and the mutation
`not_agree_both_argv0` (`argv0.ll`, outside F6: no observation agrees with both its `"x"` and its
`"todo"` run). The whole-run instance is
`ArgvStrSimExamples.obsStrEq_mainargs` (`ObsStrEqStmt`'s equation on `mainargs.ll` at names `"x"`
and `"todo"`), and the argv-dependent mutation is
`ArgvStrSimExamples.not_obsStrEq_argv0` (`argv0.ll`, outside F6, reads the string block, and the
two names give different results), which is why `InF6` (through the rows) is needed. The pieces'
own instances are listed in `ArgvStrSimAsm`'s and `ArgvStrEntry`'s module docstrings.

Standard axioms only.
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.GlueF6Full (equiv_F6F_noArgc_stmt noArgc_of_indep)

/-- **The headline without `ArgcFileOk`, from its open premises** (module docstring): the two
binders are the premises still open. -/
theorem equiv_F6F_noArgc_of_rows (hV : StrLinkVStmt) (hLow : StrLowStmt) :
    equiv_F6F_noArgc_stmt :=
  noArgc_of_indep Equiv.Whole.GlueF6FullParts.equiv_F6F
    (argvFileIndep6_of_obsStrEq (obsStrEq_of (stepStrSim_of_rows hV hLow) entryStrStmt))

/-- **The same, with F5 split into its pieces**: `StrLowStartStmt` is `strLowStart`, so the open
set reads as the rows, `StrKeepStmt` and `StrNewStmt` in place of `StrLowStmt`. -/
theorem equiv_F6F_noArgc_of_rows' (hV : StrLinkVStmt) (hK : StrKeepStmt) (hN : StrNewStmt) :
    equiv_F6F_noArgc_stmt :=
  equiv_F6F_noArgc_of_rows hV (strLowStmt_of strLowStart hK hN)

end Equiv.Whole.ArgvStrEq
