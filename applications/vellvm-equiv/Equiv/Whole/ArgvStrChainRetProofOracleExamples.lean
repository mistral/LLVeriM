import Equiv.Whole.ArgvStrChainRetProofExamples
import Equiv.Whole.ArgvStrOracle6ExamplesPco

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `retResumeFn` at the real witness oracle

ArgvStrChainRetProofExamples' `pco_ret_resume` runs `ptr_callee_out.ll` at the stand-in `oP`. Here
is the same reached resume at `oracleOf6 pcoP pcoM "todo"` itself (`oR`), the oracle case 5's
statement is about. The return is the 15th configuration of the closed run at `oPR`, which answers
`oracleOf6`'s values on every tick the run reads (ArgvStrOracle6ExamplesPco); it is moved to
`oR` by `pco_reach_of_oPR`. Every suspended frame reached at `oR` is pinned (`pcoR_callSuspPin`:
`pco_reach_mem` puts the configuration in the run at `oPR`, and every configuration of that run has
its suspended frames pinned, `pcoR_runPins`, by `decide +kernel`); `resume_step` is the L step
`retResumeFn` takes.

`argc_tail.ll`'s instance at its real oracle is the restated `tail_ret_resume`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainRetProofOracleExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.ChainRet
open Equiv.Whole.ArgvStrEq.ChainRetExamples (plainVS_of_intvB)
open Equiv.Whole.ArgvStrChainCallerExamples (runG reach_of_runG belowTop pcoM pinsB pin_of)
open Equiv.Whole.ArgvStrEq.ChainRetProofExamples (resume_step retIntB topFrameEmpty_of_B)
open Equiv.Whole.ArgvStrEq.Oracle6Examples (pcoP oPR pco_reach_mem pco_reach_of_oPR)

local instance whoMain : Who := Who.main

/-- `oracleOf6`, LLVM2Lean's witness oracle for `ptr_callee_out.ll`'s `"todo"` run. -/
noncomputable abbrev oR : Orc := Equiv.Whole.F6.oracleOf6 pcoP pcoM "todo"

/-- Every configuration of the closed run at `oPR` has its suspended frames pinned. -/
theorem pcoR_runPins : (runG pcoM 2 "todo" oPR 40).all (pinsB pcoM) = true := by decide +kernel

/-- **Every suspended frame reached at `oracleOf6` is `CallSuspPin`** (`ptr_callee_out.ll`). -/
theorem pcoR_callSuspPin :
    ∀ y, ReachL pcoM 2 (argcArgsL "todo") oR y → ∀ fr, CallFrame.fn fr ∈ belowTop y →
      CallSuspPin oR pcoM fr fr.site := by
  intro y hy fr hfr
  have hy' := List.all_eq_true.1 pcoR_runPins y (pco_reach_mem y hy)
  exact pin_of (List.all_eq_true.1 hy' _ hfr)

theorem pcoR_retIntB : retIntB 2 false (runG pcoM 2 "todo" oPR 40)[14]? = true := by decide +kernel

/-- **Instance** (`ptr_callee_out.ll`, a non-`tail` call, at `oracleOf6 pcoP pcoM "todo"`): `@get`'s
return into `@main` is reached, `@main`'s frame is pinned, and the machine resumes it at `pc + 1`
with `w` bound, at the same state; the successor is reached. -/
theorem pcoR_ret_resume : ∃ w fr st s,
    ReachL pcoM 2 (argcArgsL "todo") oR (.ret (.ret w) (.fn fr :: st), s) ∧
    fr.fn = 2 ∧ fr.tail = false ∧ CallSuspPin oR pcoM fr fr.site ∧
    machineT {} pcoM oR (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) ∧
    (resumeFr fr w).pc = fr.pc + 1 ∧ (resumeFr fr w).env = fr.env.push w ∧
    ReachL pcoM 2 (argcArgsL "todo") oR (.exec (.fn (resumeFr fr w)) st, s) := by
  have h := pcoR_retIntB
  unfold retIntB at h
  split at h
  · rename_i w fr st s hn
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hw, hf⟩, ht⟩, -⟩ := h
    have hr := pco_reach_of_oPR (reach_of_runG (List.mem_of_getElem? hn))
    have hP := pcoR_callSuspPin _ hr fr (by simp [belowTop])
    have hM := resume_step (st := st) (s := s) hP (plainVS_of_intvB hw) (fun h1 => by
      rw [ht] at h1; cases h1)
    exact ⟨w, fr, st, s, hr, hf, ht, hP, hM, rfl, rfl, .step hr hM⟩
  · cases h

/-- **Mutation** (the resumed `pc`): at `pcoR_ret_resume`'s return, the caller resumed at the
suspended `pc` is not the machine's successor at `oracleOf6`. -/
theorem pcoR_resume_not_stale : ∃ w fr st s,
    ReachL pcoM 2 (argcArgsL "todo") oR (.ret (.ret w) (.fn fr :: st), s) ∧
    ∀ l, machineT {} pcoM oR (.ret (.ret w) (.fn fr :: st), s) ≠
      .ret l (.inl (.exec (.fn { resumeFr fr w with pc := fr.pc }) st, s)) := by
  obtain ⟨w, fr, st, s, hr, -, -, -, hM, -⟩ := pcoR_ret_resume
  refine ⟨w, fr, st, s, hr, fun l h => ?_⟩
  rw [hM] at h
  simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq, MState.exec.injEq,
    CallFrame.fn.injEq] at h
  have hpc := congrArg FnFrame.pc h.2.1.1
  simp [resumeFr] at hpc

end Equiv.Whole.ArgvStrEq.ChainRetProofOracleExamples
