import Equiv.Whole.ArgvStrLowNewWf
import Equiv.Whole.ArgvStrLowGuardExamples
import Equiv.Whole.ArgvStrAvoidReached

/-!
# Rule 6 for `wf_reach6`

`wf_reach6 : OnReach fun _ _ _ _ x => x.2.mem.Wf` (`ArgvStrLowNewWf`).

* **Instance** (`wf_start_mainargs`): `wf_start6`, `wf_reach6`'s start arm, applied to the real
  `"todo"` set-up run of the corpus program `mainargs.ll` (`@main(i32, ptr)`) at `oracleOf6`'s shape
  `ArgvStrSimExamples.oM`: the reached start configuration (`ReachL`) has a well-formed memory. The
  memory is not trivial: it has five blocks (null and two from `initModule`, then `argvSetupL`'s
  two `allocGlobal`s).
* **Mutation** (`not_wf_dropBlocks`): the same reached memory with its block table emptied is not
  `Mem.Wf` (`nonnull` fails), so the conclusion is not `True`.

* **Statement-level instance** (`wf_mainargs_all`): `wf_reach6` at
  `ArgvStrAvoidReached.strCtx_mainargs`, a premise-free `StrCtx` of `mainargs.ll` at the real oracle
  `oracleOf6 mainargsP mainargsM "todo"`: `Mem.Wf` at every `ReachL` configuration of that run.

**Premises.** `wf_start6` takes only the set-up run, which the instance discharges; `wf_mainargs_all`
takes none. Owed: a reached function-frame resume `.ret r (.fn fr :: st)` of a
corpus program with a call, which exercises the `FrameF4` → `copiesOK_of_noByval` arm (mainargs.ll
has no call).

**Status:** proved; kernel evaluation only (`decide +kernel`), no `native_decide`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.WfEx

open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ExamplesRunF1 (mainargsM)

/-- `start?`'s configuration comes from a returning set-up run. -/
theorem run_of_start? {m : Module} {file : String} {o : Orc} {x : MCfg}
    (h : start? m file o = some x) :
    ∃ l c, (mainSetupG m 0 (argcArgsL file)).run o St.init = .ret l (.ok c, x.2) := by
  unfold start? at h
  split at h
  · rename_i l c s heq
    cases h
    exact ⟨l, c, heq⟩
  · cases h

/-- **Instance**: the reached start of `mainargs.ll`'s `"todo"` run at `oM` has a well-formed
memory with five blocks, by `wf_start6`. -/
theorem wf_start_mainargs :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ x.2.mem.Wf ∧ x.2.mem.blocks.size = 5 := by
  cases h : start? mainargsM "todo" oM with
  | none => exact absurd h (by decide +kernel)
  | some x =>
    obtain ⟨l, c, hr⟩ := run_of_start? h
    refine ⟨x, reach_start h, wf_start6 hr, ?_⟩
    have hb : (start? mainargsM "todo" oM).all (·.2.mem.blocks.size == 5) = true := by
      decide +kernel
    rw [h] at hb
    simpa using hb

/-- **Mutation**: a memory with no block (the reached memory with its table emptied) is not
`Mem.Wf`. -/
theorem not_wf_dropBlocks (mm : Mem) : ¬ ({ mm with blocks := #[] } : Mem).Wf := by
  intro h
  have := h.nonnull
  simp at this

/-- The mutation at the reached start of `wf_start_mainargs`. -/
theorem wf_start_mutated :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ x.2.mem.Wf ∧
      ¬ ({ x.2.mem with blocks := #[] } : Mem).Wf := by
  obtain ⟨x, hx, hw, -⟩ := wf_start_mainargs
  exact ⟨x, hx, hw, not_wf_dropBlocks _⟩

/-- **Statement-level instance**: at the real oracle `oracleOf6`, every `ReachL`
configuration of `mainargs.ll`'s `"todo"` run has a well-formed memory, by `wf_reach6` at the
premise-free `StrCtx` instance `ArgvStrAvoidReached.strCtx_mainargs`. -/
theorem wf_mainargs_all :
    ∀ x, ReachL mainargsM 0 (argcArgsL "todo")
      (Equiv.Whole.F6.oracleOf6 Equiv.Whole.ExamplesRunF1.mainargsP mainargsM "todo") x →
      x.2.mem.Wf := by
  obtain ⟨fn, l, s1, hS⟩ := Equiv.Whole.ArgvStrAvoidReached.strCtx_mainargs
  exact wf_reach6 _ _ _ fn l s1 hS

end Equiv.Whole.ArgvStrEq.WfEx
