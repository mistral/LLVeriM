import FVM.Core.Machine.Frame
import FVM.Core.Iteration.Fuel

/-!
# The machine, one step at a time (docs: machine layer, "FVM.Core.Machine.SmallStep")

The machine step `mstep F` executes at most one frame primitive: a step of the top frame (`fstep`),
a call that pushes a frame (`init`), or a return into the caller (`resume`); a result on the empty
stack ends the run and executes none. Driving it `n` times gives the configuration after `n` steps
(`stepN`), an executable function in any monad; over a reader it is deterministic once the reader
value is fixed.

Two facts make the step-by-step view the *same* semantics as the run, not a second one:

* `runM_eq_stepN`: for every `n`, the run is "`n` steps, then the run from where they stopped";
* `stepN_le_run`: the prefix of `n` steps, with "out of steps" read as `⊥`, is below the run; so a
  prefix that finishes gives the run's result (`runM_of_stepN_inr`).

Both are the iteration layer's facts on the generic `iter` (`iterN`, `iter_eq_iterN`,
`iterN_le_iter`, `Iteration.Fuel`), specialised to the machine. Read with "unfinished" as the
bottom, a prefix is the bounded unrolling `iterFuel` (`iterN_stuck_eq_iterFuel`), so bounded checks
apply to machine prefixes (docs: iteration layer, "FVM.Core.Iteration.Fuel"; machine layer,
"FVM.Core.Machine.Bounded").
-/

open Lean.Order

namespace FVM

/-! ## The machine, step by step -/

section Machine
variable {m : Type → Type} [Monad m] {C Fr R : Type}

/-- **The configuration after `n` machine steps** (docs: machine layer,
"FVM.Core.Machine.SmallStep"): one frame primitive per step; `.inr r` once the outermost frame has
returned. Executable in any monad. -/
def stepN (F : FrameSem m C Fr R) (n : Nat) (s : MState C Fr R) : m (MState C Fr R ⊕ R) :=
  iterN (mstep F) n s

/-- No step: the machine is still running, at `s`. -/
@[simp] theorem stepN_zero (F : FrameSem m C Fr R) (s : MState C Fr R) :
    stepN F 0 s = pure (.inl s) := rfl

/-- `n + 1` steps are one machine step, then `n` more if the machine is still running; by `rfl`,
since `stepN` has no fixpoint. -/
theorem stepN_succ (F : FrameSem m C Fr R) (n : Nat) (s : MState C Fr R) :
    stepN F (n + 1) s = (mstep F s >>= Sum.elim (stepN F n) (fun r => pure (.inr r))) := rfl

/-- One step is one machine step: `mstep F`, which runs at most one frame primitive. -/
theorem stepN_one [LawfulMonad m] (F : FrameSem m C Fr R) (s : MState C Fr R) :
    stepN F 1 s = mstep F s :=
  iterN_one _ s

/-- `k + n` steps are `k` steps, then `n` more if the machine is still running: a prefix splits at
any point (`iterN_add` on the machine). -/
theorem stepN_add [LawfulMonad m] (F : FrameSem m C Fr R) (k n : Nat) (s : MState C Fr R) :
    stepN F (k + n) s = (stepN F k s >>= Sum.elim (stepN F n) (fun r => pure (.inr r))) :=
  iterN_add _ k n s

variable [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]

/-- **The run is `n` machine steps, then the run from the configuration they reached.** -/
theorem runM_eq_stepN (F : FrameSem m C Fr R) (n : Nat) (s : MState C Fr R) :
    runM F s = (stepN F n s >>= kont (runM F)) :=
  iter_eq_iterN _ n s

/-- **`stepN_le_run`** (docs: machine layer, "FVM.Core.Machine.SmallStep"): a finite prefix of
single machine steps, with "not finished" read as `⊥`, is below the machine run. With a computable
bottom, the same prefix is the bounded unrolling `iterFuel (mstep F) n` of the iteration layer
(`iterN_stuck_eq_iterFuel`). -/
theorem stepN_le_run (F : FrameSem m C Fr R) (n : Nat) (s : MState C Fr R) :
    (stepN F n s >>= kont (fun _ => ⊥)) ⊑ runM F s :=
  iterN_le_iter _ n s

/-- **A prefix that finishes gives the run's result**: if `n` steps end the run in every branch,
with effects and result `y`, the run is `y`. -/
theorem runM_of_stepN_inr (F : FrameSem m C Fr R) (n : Nat) (s : MState C Fr R) (y : m R)
    (h : stepN F n s = Sum.inr <$> y) : runM F s = y :=
  iter_of_iterN_inr _ n s y h

/-- A prefix with no effect, still running, does not change the run. -/
theorem runM_of_stepN_inl (F : FrameSem m C Fr R) (n : Nat) (s s' : MState C Fr R)
    (h : stepN F n s = pure (.inl s')) : runM F s = runM F s' :=
  iter_of_iterN_inl _ n s s' h

variable [BindAdm m]

/-- **Small steps compute the big step**: a prefix of machine steps from a call on the empty stack
that finishes with `y` means the big-step call is `y`. -/
theorem callBig_of_stepN_inr (F : FrameSem m C Fr R) (n : Nat) (c : C) (y : m R)
    (h : stepN F n (.call c []) = Sum.inr <$> y) : callBig F c = y := by
  rw [← runM_call_nil]; exact runM_of_stepN_inr F n _ y h

end Machine

end FVM
