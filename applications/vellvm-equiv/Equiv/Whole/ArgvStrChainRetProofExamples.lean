import Equiv.Whole.ArgvStrChainRetProof
import Equiv.Whole.ArgvStrChainRetLExamples
import Equiv.Whole.ArgvStrChainCallerTailExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `retResumeFn`, case 5's `fn` arm

`retResumeFn` (ArgvStrChainRetProof) takes the L step at a return into a suspended caller from
`CallerF6`'s frame pin `CallSuspPin` alone: `resume_step` below is that step, as the proof does it
(`machineT_ret_fn` for a non-`tail` call; for a `tail` call `machineT_ret_fn_tail`, whose reveal is
the identity at `TopFrameEmpty s.mem`, `CallGlue.hide_of_topFrameEmpty`). The successor is the
resumed frame `resumeFr fr w` (`pc + 1`, `env.push w`) at the **same** state `s`, which is where
`retResumeFn` places the resumed caller's `MidF6R`. These are LLVM2Lean's own runs, on the `"todo"`
file: `ptr_callee_out.ll` at the stand-in oracle `oP` of `oracleOf6`'s shape (ArgvStrChainCallerExamples),
`argc_tail.ll` at the real witness oracle `oR = oracleOf6 tailP tailM "todo"` (ArgvStrOracle6Examples),
and the out-of-fragment mutant `argc_tail_alloca.ll` at the stand-in `oT`.

**Instances** (a reached return of a defined function into `@main`, through `resume_step`, at the
pins those files prove for every reached suspended frame):
* `pco_ret_resume`, `ptr_callee_out.ll`: the run's 15th configuration is `@get`'s `ret i32 %v` into
  `@main`, suspended (not `tail`) at `%v = call i32 @get(ptr %slot)`; the next configuration is
  `@main` resumed at `pc + 1` with the result bound, at the same state, and it is reached.
* `tail_ret_resume`, `argc_tail.ll`: the run's 5th configuration is `@get`'s return into `@main`
  suspended at `%v = tail call i32 @get(i32 %argc)` (`fr.tail = true`); `@main` has no `alloca`, so
  its memory frame owns no block (`TopFrameEmpty`), and the step is the same resume at the same state.

**Mutations** (they fire on the resume):
* `aM_tail_reveal` (the tail branch's `TopFrameEmpty`, from `CallSuspPin`'s `hasAllocaL` clause):
  in `argc_tail_alloca.ll` (`@main` has `%p = alloca i32`) the reached return into the `tail` frame
  has a plain result, but the frame is `CallSuspPin` at no call and its memory frame owns a block; the
  machine resumes `resumeFr fr w` at a **different** state (the reveal `hideMem false` marks the
  block), so `resume_step`'s conclusion fails there.
* `pco_resume_not_stale` (the `pc` of the resumed frame): at `pco_ret_resume`'s return, the frame
  resumed at the suspended `pc` (not `pc + 1`) is not the machine's successor.

**Not here.** `oP` is not `oracleOf6 p m "todo"`: `ptr_callee_out.ll`'s instance at the real oracle
is not proved here. `argc_tail.ll`'s is `tail_ret_resume` above; `oT` is kept only for the mutant,
which is outside F6. The statement-level reached `CallerF6` is outside this proof.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainRetProofExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.ChainRet
open Equiv.Whole.ArgvStrEq.ChainRetExamples (intvB plainVS_of_intvB)
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq)
open Equiv.Whole.ArgvStrChainCallerExamples (runG reach_of_runG belowTop pcoM oP pco_callSuspPin)
open Equiv.Whole.ArgvStrChainCallerTailExamples (aM oT oR tM_callSuspPin
  not_callSuspPin_tail_alloca)
open Equiv.Whole.ArgvStrEq.Oracle6Examples (tailM oTR tail_reach_of_oTR)
open Equiv.Sim.CallF3 (PlainVS)

local instance whoMain : Who := Who.main

/-! ## The step `retResumeFn` takes -/

/-- **The resume step from the pin** (`retResumeFn`'s L step): at a return of a plain `w` into a
frame that is `CallSuspPin`, the machine resumes `resumeFr fr w` at the same state, when a `tail`
frame's memory frame owns no block. -/
theorem resume_step {o : Orc} {m : Module} {fr : FnFrame} {c : Call} {st : List CallFrame}
    {s : St} {w : Val} (hP : CallSuspPin o m fr c) (hw : PlainVS (o := o) s w)
    (hT : fr.tail = true → TopFrameEmpty s.mem) :
    machineT {} m o (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) := by
  obtain ⟨fr0, g, fng, vs, tl, caller, b, s0, rfl, hfc, -, -, hCF4, hbv, -⟩ := hP
  cases tl with
  | false => exact machineT_ret_fn hfc hCF4 hw
  | true =>
    have hTE := hT rfl
    have h := machineT_ret_fn_tail (st := st) hfc (hbv rfl) hCF4
      (by rw [CallGlue.hide_of_topFrameEmpty hTE]; exact hw)
    rwa [CallGlue.hide_of_topFrameEmpty hTE] at h

/-- The innermost memory frame owns no block. -/
def topEmptyB (s : St) : Bool :=
  match s.mem.frames with
  | f :: _ => f.blks.isEmpty
  | [] => false

theorem topFrameEmpty_of_B {s : St} (h : topEmptyB s = true) : TopFrameEmpty s.mem := by
  unfold topEmptyB at h
  split at h
  · rename_i f frs hf
    exact ⟨f, frs, hf, List.isEmpty_iff.1 h⟩
  · cases h

theorem not_topFrameEmpty_of_B {s : St} (h : topEmptyB s = false) : ¬ TopFrameEmpty s.mem := by
  rintro ⟨f, frs, hf, he⟩
  simp [topEmptyB, hf, he] at h

/-! ## Instances -/

/-- A return of an integer into a frame of function `fn` with `tail` flag `tl` (and, at a `tail`
frame, an innermost memory frame without blocks). -/
def retIntB (fn : FnId) (tl : Bool) : Option MCfg → Bool
  | some (.ret (.ret w) (.fn fr :: _), s) =>
    intvB w && fr.fn == fn && fr.tail == tl && (!tl || topEmptyB s)
  | _ => false

/-- **A reached resume** from a `retIntB` configuration of a run whose suspended frames are pinned. -/
theorem resume_of_retIntB {m : Module} {f : FnId} {file : String} {o : Orc} {fuel n : Nat}
    {fn : FnId} {tl : Bool}
    (hpins : ∀ y, ReachL m f (argcArgsL file) o y → ∀ fr, CallFrame.fn fr ∈ belowTop y →
      CallSuspPin o m fr fr.site)
    (h : retIntB fn tl (runG m f file o fuel)[n]? = true) :
    ∃ w fr st s, ReachL m f (argcArgsL file) o (.ret (.ret w) (.fn fr :: st), s) ∧
      fr.fn = fn ∧ fr.tail = tl ∧ CallSuspPin o m fr fr.site ∧
      machineT {} m o (.ret (.ret w) (.fn fr :: st), s) =
        .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) ∧
      (resumeFr fr w).pc = fr.pc + 1 ∧ (resumeFr fr w).env = fr.env.push w ∧
      ReachL m f (argcArgsL file) o (.exec (.fn (resumeFr fr w)) st, s) := by
  unfold retIntB at h
  split at h
  · rename_i w fr st s hn
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hw, hf⟩, ht⟩, hT⟩ := h
    have hr := reach_of_runG (List.mem_of_getElem? hn)
    have hP := hpins _ hr fr (by simp [belowTop])
    have hM := resume_step (st := st) hP (plainVS_of_intvB hw) (fun h1 => by
      rcases hT with h2 | h2
      · rw [← ht, h1] at h2; cases h2
      · exact topFrameEmpty_of_B h2)
    exact ⟨w, fr, st, s, hr, hf, ht, hP, hM, rfl, rfl, .step hr hM⟩
  · cases h

theorem pco_retIntB : retIntB 2 false (runG pcoM 2 "todo" oP 40)[14]? = true := by decide +kernel

/-- **Instance** (`ptr_callee_out.ll`, a non-`tail` call): `@get`'s return into `@main` is reached,
`@main`'s frame is pinned, and the machine resumes it at `pc + 1` with `w` bound, at the same state. -/
theorem pco_ret_resume : ∃ w fr st s,
    ReachL pcoM 2 (argcArgsL "todo") oP (.ret (.ret w) (.fn fr :: st), s) ∧
    fr.fn = 2 ∧ fr.tail = false ∧ CallSuspPin oP pcoM fr fr.site ∧
    machineT {} pcoM oP (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) ∧
    (resumeFr fr w).pc = fr.pc + 1 ∧ (resumeFr fr w).env = fr.env.push w ∧
    ReachL pcoM 2 (argcArgsL "todo") oP (.exec (.fn (resumeFr fr w)) st, s) :=
  resume_of_retIntB pco_callSuspPin pco_retIntB

theorem tail_retIntB : retIntB 0 true (runG tailM 0 "todo" oTR 40)[4]? = true := by decide +kernel

/-- **Instance** (`argc_tail.ll`, a `tail` call), at the real witness oracle
`oR = oracleOf6 tailP tailM "todo"`: `@get`'s return into `@main`'s `tail` frame is reached; the tail
branch applies (`TopFrameEmpty`), and the machine resumes `@main` at the same state. The configuration
is the 5th of the closed run at `oTR` (`initAns6`'s answers, ArgvStrOracle6Examples), moved to `oR`
by `tail_reach_of_oTR`; the pin at `oR` is `tM_callSuspPin`. -/
theorem tail_ret_resume : ∃ w fr st s,
    ReachL tailM 0 (argcArgsL "todo") oR (.ret (.ret w) (.fn fr :: st), s) ∧
    fr.fn = 0 ∧ fr.tail = true ∧ CallSuspPin oR tailM fr fr.site ∧
    machineT {} tailM oR (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) ∧
    (resumeFr fr w).pc = fr.pc + 1 ∧ (resumeFr fr w).env = fr.env.push w ∧
    ReachL tailM 0 (argcArgsL "todo") oR (.exec (.fn (resumeFr fr w)) st, s) := by
  have h := tail_retIntB
  unfold retIntB at h
  split at h
  · rename_i w fr st s hn
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hw, hf⟩, ht⟩, hT⟩ := h
    have hr := tail_reach_of_oTR (reach_of_runG (List.mem_of_getElem? hn))
    have hP := tM_callSuspPin _ hr fr (by simp [belowTop])
    have hM := resume_step (st := st) hP (plainVS_of_intvB hw) (fun h1 => by
      rcases hT with h2 | h2
      · rw [← ht, h1] at h2; cases h2
      · exact topFrameEmpty_of_B h2)
    exact ⟨w, fr, st, s, hr, hf, ht, hP, hM, rfl, rfl, .step hr hM⟩
  · cases h

/-! ## Mutations -/

/-- **Mutation** (`pc + 1` is load-bearing): at `pco_ret_resume`'s return, the caller resumed at the
suspended `pc` is not the machine's successor. -/
theorem pco_resume_not_stale : ∃ w fr st s,
    ReachL pcoM 2 (argcArgsL "todo") oP (.ret (.ret w) (.fn fr :: st), s) ∧
    CallSuspPin oP pcoM fr fr.site ∧
    ∀ l, machineT {} pcoM oP (.ret (.ret w) (.fn fr :: st), s) ≠
      .ret l (.inl (.exec (.fn { resumeFr fr w with pc := fr.pc }) st, s)) := by
  obtain ⟨w, fr, st, s, hr, -, -, hP, hM, -⟩ := pco_ret_resume
  refine ⟨w, fr, st, s, hr, hP, fun l h => ?_⟩
  rw [hM] at h
  simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq, MState.exec.injEq,
    CallFrame.fn.injEq] at h
  have hpc := congrArg FnFrame.pc h.2.1.1
  simp [resumeFr] at hpc

/-- `argc_tail_alloca.ll`'s return into the `tail` frame of an `@main` with an `alloca`: the result
is an integer, the frame's memory frame owns a block, and the machine resumes `resumeFr fr w` in the
same frame stack but at another state. -/
def tailRevealB : Option MCfg → Bool
  | some (.ret (.ret w) (.fn fr :: st), s) =>
    intvB w && fr.tail && !topEmptyB s &&
    (match aM.funcs[fr.fn]? with
     | some caller => Equiv.Corr.hasAllocaL caller
     | none => false) &&
    (match step? aM oT (.ret (.ret w) (.fn fr :: st), s) with
     | some (_, (.exec (.fn fr') st', s')) =>
       decide (fr' = resumeFr fr w) && decide (st' = st) && !decide (s' = s)
     | _ => false)
  | _ => false

theorem aM_tailRevealB : tailRevealB (runG aM 0 "todo" oT 40)[5]? = true := by decide +kernel

/-- **Mutation** (the tail branch's `TopFrameEmpty`, i.e. `CallSuspPin`'s `hasAllocaL` clause, is
load-bearing): with an `alloca` in `@main`, the reached return of a plain integer into its `tail` frame
is not pinned, its memory frame owns a block, and the machine's resume moves the state, so the step is
not `resume_step`'s (the resumed caller is not at `s`). -/
theorem aM_tail_reveal : ∃ w fr st s,
    ReachL aM 0 (argcArgsL "todo") oT (.ret (.ret w) (.fn fr :: st), s) ∧
    PlainVS (o := oT) s w ∧ fr.tail = true ∧ (∀ c, ¬ CallSuspPin oT aM fr c) ∧
    ¬ TopFrameEmpty s.mem ∧
    (∃ l s', machineT {} aM oT (.ret (.ret w) (.fn fr :: st), s) =
      .ret l (.inl (.exec (.fn (resumeFr fr w)) st, s')) ∧ s' ≠ s) ∧
    ∀ l, machineT {} aM oT (.ret (.ret w) (.fn fr :: st), s) ≠
      .ret l (.inl (.exec (.fn (resumeFr fr w)) st, s)) := by
  have h := aM_tailRevealB
  unfold tailRevealB at h
  split at h
  · rename_i w fr st s hn
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hw, ht⟩, hT⟩, ha⟩, hs⟩ := h
    have hr := reach_of_runG (List.mem_of_getElem? hn)
    split at ha
    · rename_i caller hf
      split at hs
      · rename_i l fr' st' s' hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hs
        obtain ⟨⟨rfl, rfl⟩, hne⟩ := hs
        have hM := step?_eq hstep
        refine ⟨w, fr, st', s, hr, plainVS_of_intvB hw, ht,
          not_callSuspPin_tail_alloca ht hf ha, not_topFrameEmpty_of_B hT, ⟨l, s', hM, hne⟩,
          fun l' h' => ?_⟩
        rw [hM] at h'
        simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
        exact hne h'.2.2
      · cases hs
    · cases ha
  · cases h

end Equiv.Whole.ArgvStrEq.ChainRetProofExamples
