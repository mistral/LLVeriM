import Equiv.Whole.ArgvStrSimTop
import Equiv.Whole.ArgvStrSimExamples
import Equiv.Whole.ArgvStrAvoidStartExamples
import Equiv.Whole.RunHypF6Mainargs
import Equiv.Whole.MemPtrsEntryF6Examples
import Equiv.Sim.CodeSim

/-!
# Rule 6 for `ArgvStrSimTop`

`equiv_F6F_noArgc_of_rows'` concludes `equiv_F6F_noArgc_stmt` from the open rows. This file checks
its conclusion's shape on a real program, with the open rows (`StrLinkVStmt`, `StrKeepStmt`,
`StrNewStmt`) kept as named hypotheses, and gives a mutation where that shape fails.

**Instance** (`mainargs.ll`, an argc `@main : i32 (i32, ptr)`):
* `noArgc_mainargs_x`: from the rows, on the file name `"x"`, LLVM2Lean's run at the real oracle
  `oracleOf6 mainargsP mainargsM "x"` agrees with Vellvm's observation `mainargsObs` (`i32 1`).
  Every premise of the headline other than the rows is discharged: `InF6` (`inF6_mainargs`),
  `CorrP` (`corrP_mainargs`), `FileOk "x"` and `RunHypF6` (`runHypF6_mainargs`).
  `startL` is `argcArgsL "x"` (`Glue.startL_argv`), and Vellvm's observation is the unique one
  (`ObsV.unique` with `obs_mainargs`).
* `not_argcFileOk_mainargs_x`: this name is outside `equiv_F6F_stmt` (`ArgcFileOk` fails), so
  the instance is exactly the case the rows add.

**Mutation**: `not_agree_both_argv0`. `argv0.ll` (H13, returns `argv[0][0]`, outside F6) has no
observation that agrees with both its `"x"` run and its `"todo"` run (`120` and `116`, at the
stand-in oracle `ArgvStrSimExamples.oM` of `oracleOf6`'s shape). The headline's conclusion for
`"x"`, combined with `equiv_F6F_stmt` for `"todo"`, would need one such observation; so a program
that reads the string block breaks the conclusion, and `InF6` is load-bearing.
-/

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.ArgvStrSimTopExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP mainargsObs corrP_mainargs obs_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrAvoidStartExamples (mainIdx_mainargs fn_mainargs)
open Equiv.Whole.RunHypF6Mainargs (runHypF6_mainargs)
open Equiv.Whole.ArgvStrSimExamples (fileOk_x oM argv0M obsL_of_quietRet run_argv0_x
  run_argv0_todo)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole (runL RetRel)
open Equiv (ObsL Agree)
open Equiv.Bridge (PtrMap)

/-- **Instance**: on `mainargs.ll` and the file name `"x"`, the rows give the agreement of
LLVM2Lean's run at `oracleOf6` with Vellvm's observation `mainargsObs`. -/
theorem noArgc_mainargs_x (hV : StrLinkVStmt) (hK : StrKeepStmt) (hN : StrNewStmt)
    (ι : PtrMap) :
    Agree (RetRel ι) mainargsObs
      (ObsL (runL mainargsM 0 (argcArgsL "x") (oracleOf6 mainargsP mainargsM "x"))) := by
  obtain ⟨f, args, hs, oV, hO, hA⟩ := equiv_F6F_noArgc_of_rows' hV hK hN ι mainargsP mainargsM
    "x" inF6_mainargs corrP_mainargs fileOk_x runHypF6_mainargs
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  rw [Equiv.Whole.Glue.startL_argv mainIdx_mainargs hf hty] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [Equiv.ObsV.unique obs_mainargs hO]
  exact hA

/-- The name `"x"` at `mainargs.ll` is outside `equiv_F6F_stmt`: `ArgcFileOk` fails there. -/
theorem not_argcFileOk_mainargs_x : ¬ Equiv.Whole.GlueF3.ArgcFileOk mainargsM "x" := by
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  exact Equiv.Whole.GlueF3.not_argcFileOk_x mainIdx_mainargs hf hty

/-- **Mutation**: `argv0.ll` (outside F6) has no observation agreeing with both its `"x"` run and
its `"todo"` run, so the file-independence the headline concludes fails there. -/
theorem not_agree_both_argv0 (ι : PtrMap) :
    ¬ ∃ oV, Agree (RetRel ι) oV (ObsL (runL argv0M 0 (argcArgsL "x") oM)) ∧
      Agree (RetRel ι) oV (ObsL (runL argv0M 0 (argcArgsL "todo") oM)) := by
  rintro ⟨oV, h1, h2⟩
  rw [obsL_of_quietRet run_argv0_x] at h1
  rw [obsL_of_quietRet run_argv0_todo] at h2
  cases oV with
  | div c => exact h1
  | fin o e =>
    cases e with
    | ret v =>
      have := Equiv.Sim.CodeSim.valRel_unique_scalar (.inl ⟨_, rfl⟩) h1.2 h2.2
      simp at this
    | _ => exact h1.2

end Equiv.Whole.ArgvStrSimTopExamples
