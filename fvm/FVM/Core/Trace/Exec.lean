import FVM.Core.Trace.Adequacy

/-!
# The executable driver: a fuelled, tail-recursive loop over a step

The run of a loop `iter step` is a least fixpoint (docs: base layer, "A loop is a step function").
It computes when it halts, but its unfolding is not tail-recursive, and neither is `iterFuel`:
neither survives the millions of steps of a long run, such as a differential test's, on the native
call stack. `Exec.loop` runs the same step one configuration at a time in a loop whose recursive
call is a tail call, which the compiler turns into a jump (docs: trace layer,
"FVM.Core.Trace.Exec").

* `Exec.loop step π tap n acc o x` runs the step `step : X → T E (X ⊕ Y)` at most `n` times,
  appending the events to `acc`. A step that never diverges (`StepNoDiv`), such as the machine's
  step when the primitives never diverge (docs: trace layer, "Loop-free primitives"), returns
  `.ret`; a step whose value is a `.div` is reported as `Halt.stuck`. `tap` is an observer: after
  each step that returns, it sees the summary `π x` of the configuration the step started from,
  taken before the step, and the events the step emitted, and folds them into an extra
  accumulator. An observer that reads the whole configuration takes `π := id`; one that reads
  nothing takes a constant summary.
* `Exec.Halt` tells the three ends apart: a result (`done`), a timeout (`outOfFuel`, with the
  configuration reached), and a step whose value is a `.div` (`stuck`). The driver stops there
  rather than loop; it cannot stop a step whose computation never ends.

**Adequacy.** A finished loop is the fixpoint: its events extend the accumulator by the fixpoint's
`.ret` trace, and its result is the fixpoint's (`Exec.loop_done`). A loop that ran out of fuel
made a finite run of the step's event step (`toTStep`) to the configuration it reports
(`Exec.loop_outOfFuel`).

**Why a summary taken before the step.** An observer that read the configuration once its step
has returned would make compiled code keep the configuration alive while the step runs, so a step
that updates a part of the configuration, such as an array, would find that part shared and copy
it. The loop computes the summary `π x` before the step and hands it to the observer after the
step: when the summary, such as a size, keeps no part of the configuration, the step holds the only
reference to `x` and may update it in place. With `π := id` the configuration stays alive across
the step, as an observer of the whole configuration needs.

**Compiled order.** The gain rests on the summary being computed before the step in the compiled
code, which no theorem states: `loop` binds `π x` before it matches on `step x`, and the summary is
used in two arms, so the compiler keeps the binding in front. The tests check it as Lean's
interpreter runs the loop (`FVM.Tests.Core.Trace.Exec`); a client that relies on it in natively
compiled code checks it by measurement.
-/

namespace FVM

namespace Exec

/-- How a fuelled run ends: the three ends `Exec.loop` tells apart. -/
inductive Halt (E X Y : Type) where
  /-- the run ended with `y` after emitting `evs` -/
  | done (evs : Array E) (y : Y)
  /-- the fuel ran out in configuration `x`: a timeout, the events so far kept -/
  | outOfFuel (evs : Array E) (x : X)
  /-- the step's value was a `.div`, such as `Stuck.stuck`: impossible for a step that never
  diverges (`StepNoDiv`); the driver stops rather than loop -/
  | stuck (evs : Array E)

variable {E X Y O P : Type}

/-- Run `step` at most `n` times from `x`, appending its events to `acc` and folding each step into
the observer's accumulator `o` with `tap`, which sees the summary `π x` of each configuration,
computed before the configuration's step, and the events the step emitted. The recursive call is a
tail call, so it compiles to a loop. -/
def loop (step : X → T E (X ⊕ Y)) (π : X → P) (tap : O → P → List E → O) :
    Nat → Array E → O → X → Halt E X Y × O
  | 0, acc, o, x => (.outOfFuel acc x, o)
  | n + 1, acc, o, x =>
    let px := π x
    match step x with
    | .ret l (.inl x') => loop step π tap n (acc ++ l.toArray) (tap o px l) x'
    | .ret l (.inr y) => (.done (acc ++ l.toArray) y, tap o px l)
    | .div _ => (.stuck acc, o)

/-- **A finished loop is the fixpoint**: its events extend the accumulator by the fixpoint's
trace, and its result is the fixpoint's. -/
theorem loop_done (step : X → T E (X ⊕ Y)) (π : X → P) (tap : O → P → List E → O) :
    ∀ (n : Nat) (acc : Array E) (o : O) (x : X) (out : Array E) (y : Y) (o' : O),
      loop step π tap n acc o x = (.done out y, o') →
      ∃ t, out.toList = acc.toList ++ t ∧ iter step x = .ret t y
  | 0, _, _, _, _, _, _, h => by simp [loop] at h
  | n + 1, acc, o, x, out, y, o', h => by
    rw [iter_unfold]
    simp only [loop] at h
    cases hs : step x with
    | div s => rw [hs] at h; simp at h
    | ret l r =>
      rw [hs] at h
      cases r with
      | inl x' =>
        obtain ⟨t, ht, hi⟩ := loop_done step π tap n _ _ x' out y o' h
        refine ⟨l ++ t, by simp [ht], ?_⟩
        simp [kont, hi]
      | inr y' =>
        simp only [Prod.mk.injEq, Halt.done.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, -⟩ := h
        exact ⟨l, by simp, by simp [kont]⟩

/-- **A loop that runs out of fuel has made a finite run** of the step's event step to its last
configuration, with the events it accumulated. -/
theorem loop_outOfFuel (step : X → T E (X ⊕ Y)) (π : X → P) (tap : O → P → List E → O) :
    ∀ (n : Nat) (acc : Array E) (o : O) (x : X) (out : Array E) (x' : X) (o' : O),
      loop step π tap n acc o x = (.outOfFuel out x', o') →
      ∃ t, out.toList = acc.toList ++ t ∧ (toTStep step).Star x t x'
  | 0, acc, o, x, out, x', o', h => by
    simp only [loop, Prod.mk.injEq, Halt.outOfFuel.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    exact ⟨[], by simp, .refl x⟩
  | n + 1, acc, o, x, out, x', o', h => by
    simp only [loop] at h
    cases hs : step x with
    | div s => rw [hs] at h; simp at h
    | ret l r =>
      rw [hs] at h
      cases r with
      | inr y => simp at h
      | inl x'' =>
        obtain ⟨t, ht, hstar⟩ := loop_outOfFuel step π tap n _ _ x'' out x' o' h
        refine ⟨l ++ t, by simp [ht], .next x x'' x' l t ?_ hstar⟩
        simp [toTStep, hs]

end Exec

end FVM
