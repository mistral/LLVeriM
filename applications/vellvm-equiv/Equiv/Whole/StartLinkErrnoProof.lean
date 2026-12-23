import Equiv.Whole.StartLinkErrno
import Equiv.Whole.StartLinkErrnoEnvStep
import Equiv.Whole.StartLinkErrnoEnvStepSlow
import Equiv.Whole.StartLinkErrnoStepOrc

/-!
# Proofs of the start link's `errno` / library-state obligations (d)

Proves the statements of `StartLinkErrno.lean`:

* (d1) `libState : libState_stmt`: `DeclsBuiltin` (malloc/free/puts/putchar only) declares no
  library-state function (`strtok`/`strerror`), so `Libc.libStateObjects m = []`.
* (d2) `accessFree_errno : accessFree_errno_stmt`: under `PlainActs` every activation's `errnomem`
  is `readwrite` (`Act.kindsFree`), so `StG.accessFree`'s `errno` clause holds for any `addrs.errno`.

* (d3) `errno_step : errno_step_stmt`: `Step.errno_step_of` (StartLinkErrnoStep.lean) from five
  pieces. The step runs at the oracle `o` patched only at the step's own counters
  (`Step.patchOrc`), so the malloc allocation and the puts/putchar write succeed and `errnoSet` is
  never reached at `failed = true`. The patched oracle agrees with `o` below the step's final
  counters when `LibChoiceOk` holds (`patch_agree`, `transfer`; StartLinkErrnoStepOrc.lean). The
  `StateMapComm` walk of `envStep` under `withErrno (some q)` splits on the pushed activation's
  rights: `readwrite` (`EnvStep.envStepGA`, StartLinkErrnoEnvStep.lean) or not
  (`StepSlow.envStepSlow`, StartLinkErrnoEnvStepSlow.lean). No premise beyond `errno_step_stmt`'s
  binders: neither `PlainAttrs e.attrs` nor `paramAttrs = {}` is used.

**Status:** (d1), (d2), (d3) proved, no `sorry`; axioms propext, Classical.choice, Quot.sound.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno

private theorem declaresLibState_false (m : Module) (hB : Equiv.Corr.DeclsBuiltin m)
    (op : Libc.LibStateFn) : Libc.declaresLibState m op = false := by
  unfold Libc.declaresLibState
  rw [Array.any_eq_false]
  intro i hi
  obtain ⟨f, hf, hf'⟩ := hB i _ (Array.getElem?_eq_getElem hi)
  rw [hf]
  rcases hf' with rfl | rfl | rfl | rfl <;> simp

/-- **(d1), proved.** -/
theorem libState : libState_stmt := by
  intro m hB
  simp [Libc.libStateObjects, declaresLibState_false m hB]

/-- **(d2), proved.** -/
theorem accessFree_errno : accessFree_errno_stmt := by
  intro s q h
  have : s.acts.all (·.errnomem == .readwrite) = true := List.all_eq_true.2 fun a ha => by
    have := (h a ha).2.2
    simp only [Act.kindsFree, Bool.and_eq_true] at this
    exact this.2
  simp [withErrno, StG.accessFree, StG.setAddrs, this]

/-- **(d3), proved.** -/
theorem errno_step : errno_step_stmt :=
  Step.errno_step_of EnvStep.envStepGA StepSlow.envStepSlow Step.transfer Step.patch_agree
    Step.patch_ok

end Equiv.Whole.StartLinkErrno
