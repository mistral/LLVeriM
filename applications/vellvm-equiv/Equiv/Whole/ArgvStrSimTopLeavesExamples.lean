import Equiv.Whole.ArgvStrSimTopLeaves
import Equiv.Whole.ArgvStrSimTopExamples
import Equiv.Whole.ArgvStrSimTopPcoExamples
import Equiv.Whole.ArgvStrChainPinDeclFreePin
import Equiv.Whole.RunHypPcoF6Main

/-!
# Rule 6 for the headline over the leaves

`ArgvStrSimTopLeaves.equiv_F6F_noArgc_of_leaves (hF : FreeRunPin) : equiv_F6F_noArgc_stmt` is the
headline with every premise discharged except the leaf `FreeRunPin`. `ArgvStrSimTopExamples` and
`ArgvStrSimTopPcoExamples` check `equiv_F6F_noArgc_of_rows'`, which still takes
`StrLinkVStmt`, `StrKeepStmt` and `StrNewStmt` as hypotheses. This file applies the leaves headline
itself, with `FreeRunPin` discharged by `ArgvStrEq.freeRunPin`
(`ArgvStrChainPinDeclFreePin`). So the `mainargs.ll` instances below
hold with no hypothesis.

**Instances** (at the real oracle `oracleOf6`):
* `noArgc_leaves_mainargs_x`: on `mainargs.ll` (corpus `stage0/fidelity`, `@main(i32, ptr)`,
  `ret i32 %argc`) and the file name `"x"`, LLVM2Lean's run at `oracleOf6 mainargsP mainargsM "x"`
  agrees with Vellvm's observation `mainargsObs` (`ret i32 1`).
  * Every premise of the headline is discharged: `FreeRunPin` (`freeRunPin`), `InF6`
    (`inF6_mainargs`), `CorrP` (`corrP_mainargs`), `FileOk "x"` and `RunHypF6` (`runHypF6_mainargs`).
  * `startL` is `argcArgsL "x"` (`Glue.startL_argv`), and the observation is unique
    (`ObsV.unique` with `obs_mainargs`).
  * The name `"x"` is outside `equiv_F6F_stmt` (`ArgvStrSimTopExamples.not_argcFileOk_mainargs_x`).
* `agree_both_leaves_mainargs`: the same observation agrees with both the `"x"` run and the
  `"todo"` run at `oracleOf6`. This is the shape that the mutation refutes outside F6.
* `noArgc_leaves_pco_x hR`: on `ptr_callee_out.ll`, which calls `@put` and `%v = @get`, and the
  name `"x"`, LLVM2Lean's run at `oracleOf6 pcoP pcoM "x"` agrees with `pcoObs` (`ret i32 1`).
  `noArgc_leaves_pco_x_closed` discharges `hR` by `runHypF6_pco` (`RunHypPcoF6Main`),
  so it holds with no hypothesis.

**Mutation** (the F6 hypothesis is load-bearing):
* `argv0.ll` (`fixtures/control-flow/argv0.ll`, H13) returns `argv[0][0]`.
* `not_inF6_argv0`: it is outside F6 (kernel evaluation of `InF6`, which fails at `argvUnused`).
* `not_agree_both_leaves_argv0`: no observation agrees with both its `"x"` run (`120`) and its
  `"todo"` run (`116`). This is `ArgvStrSimTopExamples.not_agree_both_argv0`, restated with the
  program's F6 status. It is checked at the stand-in oracle `ArgvStrSimExamples.oM`, which has
  `oracleOf6`'s `argv` answers.
* So the conclusion of `agree_both_leaves_mainargs` fails on a program that reads the string block,
  and the headline's `InF6` premise is what excludes it.
* The run is not evaluated at `oracleOf6 argv0P argv0M _` itself. That oracle's first answer is
  Vellvm's address of `@main` at a `Classical.choose`n entry, so the run cannot be evaluated by
  kernel reduction.

Standard axioms only.
-/

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.ArgvStrSimTopLeavesExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP mainargsObs corrP_mainargs obs_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrAvoidStartExamples (mainIdx_mainargs fn_mainargs)
open Equiv.Whole.RunHypF6Mainargs (runHypF6_mainargs)
open Equiv.Whole.ArgvStrSimExamples (fileOk_x fileOk_todo oM argv0M)
open Equiv.Whole.ArgvStrSimTopPcoExamples (pcoP pcoM pcoObs inF6_pco corrP_pco obs_pco
  mainIdx_pco fn_pco)
open Equiv.Whole.ArgvStrEq (freeRunPin equiv_F6F_noArgc_of_leaves)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 RunHypF6)
open Equiv.Whole (runL RetRel FileOk)
open Equiv (ObsL Agree)
open Equiv.Bridge (PtrMap)

/-- The leaves headline at `mainargs.ll` on any `FileOk` name: LLVM2Lean's run at `oracleOf6`
agrees with `mainargsObs`. -/
theorem noArgc_leaves_mainargs (ι : PtrMap) (file : String)
    (hfile : FileOk file) :
    Agree (RetRel ι) mainargsObs
      (ObsL (runL mainargsM 0 (argcArgsL file) (oracleOf6 mainargsP mainargsM file))) := by
  obtain ⟨f, args, hs, oV, hO, hA⟩ := equiv_F6F_noArgc_of_leaves freeRunPin ι mainargsP mainargsM
    file inF6_mainargs corrP_mainargs hfile runHypF6_mainargs
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  rw [Equiv.Whole.Glue.startL_argv mainIdx_mainargs hf hty] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [Equiv.ObsV.unique obs_mainargs hO]
  exact hA

/-- **Instance**: the leaves headline on `mainargs.ll` and the name `"x"`, at `oracleOf6`. -/
theorem noArgc_leaves_mainargs_x (ι : PtrMap) :
    Agree (RetRel ι) mainargsObs
      (ObsL (runL mainargsM 0 (argcArgsL "x") (oracleOf6 mainargsP mainargsM "x"))) :=
  noArgc_leaves_mainargs ι "x" fileOk_x

/-- **Instance, both names**: one observation of `mainargs.ll` agrees with LLVM2Lean's `"x"` run and
its `"todo"` run, each at `oracleOf6`. `not_agree_both_leaves_argv0` refutes this shape outside
F6. -/
theorem agree_both_leaves_mainargs (ι : PtrMap) :
    ∃ oV, Agree (RetRel ι) oV
        (ObsL (runL mainargsM 0 (argcArgsL "x") (oracleOf6 mainargsP mainargsM "x"))) ∧
      Agree (RetRel ι) oV
        (ObsL (runL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo"))) :=
  ⟨mainargsObs, noArgc_leaves_mainargs ι "x" fileOk_x,
    noArgc_leaves_mainargs ι "todo" fileOk_todo⟩

/-- **Instance with calls**: the leaves headline on `ptr_callee_out.ll` and the name `"x"`, at
`oracleOf6`, with `RunHypF6 pcoP` as `hR`, a premise. -/
theorem noArgc_leaves_pco_x (hR : RunHypF6 pcoP) (ι : PtrMap) :
    Agree (RetRel ι) pcoObs (ObsL (runL pcoM 2 (argcArgsL "x") (oracleOf6 pcoP pcoM "x"))) := by
  obtain ⟨f, args, hs, oV, hO, hA⟩ := equiv_F6F_noArgc_of_leaves freeRunPin ι pcoP pcoM
    "x" inF6_pco corrP_pco fileOk_x hR
  obtain ⟨fn, hf, hty⟩ := fn_pco
  rw [Equiv.Whole.Glue.startL_argv mainIdx_pco hf hty] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [Equiv.ObsV.unique obs_pco hO]
  exact hA

/-! ## Mutation: `argv0.ll` -/

/-- `argv0.ll`, Vellvm's parse. -/
def argv0P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/control-flow/argv0.v.ast"

/-- `argv0.ll` is outside F6: its `@main` reads `argv`. -/
theorem not_inF6_argv0 : ¬ Equiv.Fragment.InF6 argv0P := by decide +kernel

/-- **Mutation**: `argv0.ll` is outside F6, and no observation agrees with both its `"x"` run and its
`"todo"` run (at the stand-in oracle `oM` with `oracleOf6`'s `argv` answers). So the shape of
`agree_both_leaves_mainargs` fails once `InF6` is dropped. -/
theorem not_agree_both_leaves_argv0 (ι : PtrMap) :
    ¬ Equiv.Fragment.InF6 argv0P ∧
      ¬ ∃ oV, Agree (RetRel ι) oV (ObsL (runL argv0M 0 (argcArgsL "x") oM)) ∧
        Agree (RetRel ι) oV (ObsL (runL argv0M 0 (argcArgsL "todo") oM)) :=
  ⟨not_inF6_argv0, Equiv.Whole.ArgvStrSimTopExamples.not_agree_both_argv0 ι⟩

/-- **Instance with calls, closed**: `noArgc_leaves_pco_x` using the premise-free
`runHypF6_pco` (whose `pcoP` is the same `vellvm_ast%` parse), so it has no hypothesis. -/
theorem noArgc_leaves_pco_x_closed (ι : PtrMap) :
    Agree (RetRel ι) pcoObs (ObsL (runL pcoM 2 (argcArgsL "x") (oracleOf6 pcoP pcoM "x"))) :=
  noArgc_leaves_pco_x Equiv.Whole.RunHypPcoF6.runHypF6_pco ι

end Equiv.Whole.ArgvStrSimTopLeavesExamples
