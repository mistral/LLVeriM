import Equiv.Whole.OutTickAt
import Equiv.Whole.RelF4CallCurExamples

/-!
# `libStepOk_putchar` at a concrete frame (rule 6)

* **Instance**: `RelF4CallCurExamples.m1`'s `putchar(i32 65)` frame from `St.init` meets every
  premise of `OutTickAt.PutcharFrame` (`putchar_frame_inst`).
* **Mutations**: there, `LibStepOk` fails at an oracle whose first answer aborts
  (`not_libStepOk_abort`) and at one whose second answer is odd (`not_libStepOk_odd`): the step
  reads both answers, so `LibStepOk` is not vacuous at an output frame and constrains both.
-/

namespace Equiv.Whole.OutTickAtExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.LibIOEnvAt Equiv.Whole.OutTickAt
open Equiv.Whole.RelF4CallCurExamples (m1 putcharD orc3)
open Equiv.Whole.RelF4EnvAtExamples (not_outOkAt_env3 not_outOkAt_odd)

/-- `m1`'s `putchar(i32 65)` frame, at the call site's attributes `{}`. -/
def putcharFrame0 : EnvFrame :=
  { decl := 0, args := [.int 32 (.val 65#32)], argTys := [.int 32], attrs := putcharD.attrs.meet {} }

theorem putcharFrame0_attrs : putcharFrame0.attrs = {} := by decide +kernel

/-- **Instance**: the premises of `PutcharFrame` at `putcharFrame0` from `St.init`. -/
theorem putchar_frame_inst : PutcharFrame m1 putcharFrame0 putcharD St.init :=
  ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl,
    by rw [putcharFrame0_attrs]; exact Equiv.Whole.LibIOPlainF4.PlainAttrs.empty,
    ⟨65#32, rfl⟩, by decide +kernel, rfl, by decide +kernel⟩

/-- **Mutation**: at `orc3` (the first answer aborts) `LibStepOk` fails at the frame. -/
theorem not_libStepOk_abort :
    ¬ LibStepOk m1 orc3 (.exec (.env putcharFrame0) [], St.init) := fun h => by
  have := libStepOk_putchar putchar_frame_inst h
  rw [putcharFrame0_attrs] at this
  exact not_outOkAt_env3 _ this

/-- An oracle whose environment answers are `0` (write), then `1` (a failed write). -/
def orcOdd : Orc := ⟨fun _ => 0, fun n => if n = 0 then 0 else 1⟩

/-- **Mutation**: at `orcOdd` (the second answer is odd) `LibStepOk` fails at the frame. -/
theorem not_libStepOk_odd :
    ¬ LibStepOk m1 orcOdd (.exec (.env putcharFrame0) [], St.init) := fun h => by
  have := (libStepOk_putchar putchar_frame_inst h).even
  revert this
  decide +kernel

end Equiv.Whole.OutTickAtExamples
