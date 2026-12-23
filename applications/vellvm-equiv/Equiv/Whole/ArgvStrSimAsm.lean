import Equiv.Whole.ArgvStrStepTriv
import Equiv.Whole.ArgvStrStepOpsCast
import Equiv.Whole.ArgvStrAccessFree
import Equiv.Whole.ArgvStrStepMemOf
import Equiv.Whole.ArgvStrStepMemIntr
import Equiv.Whole.ArgvStrAllocFree
import Equiv.Whole.ArgvStrStepCallBegin
import Equiv.Whole.ArgvStrAvoidResumeShape
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.ArgvStrAvoidAssembly
import Equiv.Whole.ArgvStrAvoidLoad
import Equiv.Whole.ArgvStrAvoidOpsCast

/-!
# The step simulation `StepStrSimStmt`, folded down to its open premises

`stepStrSim_of_kinds` (`ArgvStrStepKind`) splits `StepStrSimStmt` by `strKind` into five
`StepStrOn K`. Each kind is proved down to named premises. This file composes them, so the open
set of the whole L–L step simulation is the binder list of one theorem.

| kind | piece | file | its premise here |
|---|---|---|---|
| `.triv` | `stepStrOn_triv` | `ArgvStrStepTriv` | none |
| `.ops` | `stepStrOn_ops_of : OpsStrOfStmt` | `ArgvStrStepOpsCast` | bundle, by `opsStrHyp_of_facts` |
| `.mem` | `stepStrOn_mem_of_link memStrOf hL hF` | `ArgvStrAccessFree`, `ArgvStrStepMemIntr` (`memStrOf`, no premise) | `StrLinkStmt`, `AccessFreeStmt` |
| `.alloc` | `allocStrOf : AllocStrOfStmt` | `ArgvStrAllocFree` | bundle, by `allocStrHyp_of_facts` (`allocaPlainM_of_corrP`, `StrCtx.sb_pos`) |
| `.call` | `callStrOf_of_resumeShape hRS : CallStrOfStmt` | `ArgvStrStepCallBegin` | `CallResumeShapeStmt`; bundle, by `strHypCall_of_ctx` |

`allocStrOf` carries an unused `[Who]` instance argument (a section `variable [Who]` in
`ArgvStrAllocFree`; `AllocStrOfStmt` does not mention it), so the fold applies it at `Who.main`.

Every bundle (`OpsStrHyp`, `AllocStrHyp`, `StrHypCall`) is discharged from the link
`StrLinkStmt`'s `StrLockFacts` at the same reached configuration, in the `StrCtx` that
`StepStrOn`'s binders build.

## The three statements

* `stepStrSim_of_open hRS hL hF` — the fold with every binder a piece still needs.
* `stepStrSim_of_link hL` — `AccessFreeStmt` by `accessFree_stmt` (`ArgvStrAccessFreeAsm`) and
  `CallResumeShapeStmt` by `callResumeShape_of_shape strShape_reach`
  (`ArgvStrAvoidResumeShape`, `ArgvStrShape`).
* `stepStrSim_of_rows hV hLow` — `StrLinkStmt` by `strLink_of hV (strLinkL_of_open hLow
  strShape_reach) strShape_reach`. The L half's cases, `CallCase` and `LoadCase` included, are
  closed by `ArgvStrAvoidAssembly.strLinkL_of_open`. Its binders are exactly the open
  premises:

  | binder |
  |---|
  | `StrLinkVStmt` |
  | `StrLowStmt` |

  `StrLowStmt` is constructed by `strLowStmt_of` from pieces, including `strLowStart`.

## Rule 6

The theorems are implications, so their instances are the reached instances of the pieces they
compose: `ArgvStrAccessFreeReachedExamples.memStrHyp_reached_ptrinit` (`.mem`),
`ArgvStrStepCallExamples.strHypCall_start` (`.call`, `mainargs.ll`), `ArgvStrStepOpsCastExamples`
(`.ops`), `ArgvStrAccessFreeAsmExamples.accessFree_mainargs` (`AccessFreeStmt`) and
`ArgvStrAvoidAssemblyExamples.avAt_mainargs` (the L half). The consistency checks
`strCtx_mainargs` and `asm_pieces_mainargs` (`ArgvStrSimAsmExamples`) instantiate every proved
premise the fold uses inside its proof (`allocaPlainM_of_corrP`, `sb_pos`) at `mainargs.ll`'s real
`CorrP` and `initModule` run, so none of them is vacuous there.
-/

set_option autoImplicit false

open LLVM2Lean.IR (Who)

namespace Equiv.Whole.ArgvStrEq

/-- **`StepStrSimStmt` from the premises its pieces still take.** `.triv`, `.ops` and `.alloc` are
closed; `.mem` takes `StrLinkStmt` and `AccessFreeStmt` (its memory-intrinsic arm is `memStrOf`); `.call` takes
`CallResumeShapeStmt`. Every bundle comes from `hL`'s `StrLockFacts`. -/
theorem stepStrSim_of_open (hRS : CallResumeShapeStmt) (hL : StrLinkStmt) (hF : AccessFreeStmt) :
    StepStrSimStmt :=
  stepStrSim_of_kinds
    (stepStrOn_ops_of fun p m f fn hp hc hR hmi hf hty l s1 hi x hx _ =>
      opsStrHyp_of_facts (hL p m f fn l s1 ⟨hp, hc, hR, hmi, hf, hty, hi⟩ x hx))
    (stepStrOn_mem_of_link memStrOf hL hF)
    (@allocStrOf Who.main fun p m f fn hp hc hR hmi hf hty l s1 hi x hx _ =>
      allocStrHyp_of_facts (allocaPlainM_of_corrP hc) (sb_pos hc hi)
        (hL p m f fn l s1 ⟨hp, hc, hR, hmi, hf, hty, hi⟩ x hx))
    (callStrOf_of_resumeShape hRS fun p m f fn hp hc hR hmi hf hty l s1 hi x hx hk =>
      strHypCall_of_ctx ⟨hp, hc, hR, hmi, hf, hty, hi⟩ hk
        (hL p m f fn l s1 ⟨hp, hc, hR, hmi, hf, hty, hi⟩ x hx))
    stepStrOn_triv

/-- **`StepStrSimStmt` from the link**: `AccessFreeStmt` is
`accessFree_stmt` and `CallResumeShapeStmt` is `callResumeShape_of_shape strShape_reach`. -/
theorem stepStrSim_of_link (hL : StrLinkStmt) : StepStrSimStmt :=
  stepStrSim_of_open (callResumeShape_of_shape strShape_reach) hL accessFree_stmt

/-- **`StepStrSimStmt` from the open premises.** The binders are exactly the open premises:
`StrLinkVStmt` and `StrLowStmt`. -/
theorem stepStrSim_of_rows (hV : StrLinkVStmt) (hLow : StrLowStmt) :
    StepStrSimStmt :=
  stepStrSim_of_link
    (strLink_of hV (strLinkL_of_open hLow strShape_reach) strShape_reach)

end Equiv.Whole.ArgvStrEq
