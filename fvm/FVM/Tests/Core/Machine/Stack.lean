import FVM.Core.Machine.Stack
import FVM.Core.Machine.View

/-!
# Tests for `FVM.Core.Machine.Stack`

Two bases, outcomes `String` and a step counter as state:
* `M := SemB String Nat Option`;
* `L := SemB String Nat (LogBase Nat)`, which also logs events in the base's state.

On both: runs of `pure`, `throw`, `bind`, `map` and a loop's unrollings, and the step of a loop
on pairs `SemB.cstep` with `route` (`#guard`): an outcome keeps the state (and on `L` the log) at
the throw; the run equations, `SemB.run_iter` and `SemB.adm_run` (for a predicate admissible on the
base, "if the run ends with `p` then `R`"), instantiated. On `M`, the reader bridges on
`ReaderT Nat M`: `ReaderT.run_iterFuel` (executed and instantiated) and `ReaderT.triple_run_iff`
(a triple over a reader proved at each reader value).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.Stack

open FVM

/-- `SemB` over the `Option` base: outcomes `String`, a step counter. -/
abbrev M := SemB String Nat Option

def tick : M Unit := modify (· + 1)

/-- `Except` has no `DecidableEq`: the checks compare through `Sum` (outcome left, value right). -/
def ofExcept {ε α : Type} : Except ε α → ε ⊕ α
  | .ok a => .inr a
  | .error e => .inl e

/-- A final result with its state, as `#guard` compares it. -/
def fin {α : Type} (p : Except String α × Nat) : (String ⊕ α) × Nat := (ofExcept p.1, p.2)

/-- A run from state `s`, observed. -/
def obs {α : Type} (x : M α) (s : Nat) : Option ((String ⊕ α) × Nat) := (x.run s).map fin

/-- A result of the step on pairs, observed. -/
def obsC (y : Option ((Nat × Nat) ⊕ (Except String Nat × Nat))) :
    Option ((Nat × Nat) ⊕ ((String ⊕ Nat) × Nat)) :=
  y.map (Sum.map id fin)

/-- Count a step, then accept small numbers and throw on the others. -/
def small (n : Nat) : M Nat := do
  tick
  if n < 3 then pure n else throw "big"

#guard obs (small 2) 0 = some (.inr 2, 1)
#guard obs (small 5) 0 = some (.inl "big", 1)
#guard obs ((throw "x" : M Nat) >>= fun _ => tick) 4 = some (.inl "x", 4)
#guard obs ((· * 2) <$> small 1) 0 = some (.inr 2, 1)

/-! ## The step of a loop on pairs -/

#guard obsC (some (route (.ok (.inl 3), 1))) = some (.inl (3, 1))
#guard obsC (some (route (.ok (.inr 3), 1))) = some (.inr (.inr 3, 1))
#guard obsC (some (route (.error "e", 1))) = some (.inr (.inl "e", 1))

/-- A countdown that counts its steps and throws past 10 steps. -/
def countStep (n : Nat) : M (Nat ⊕ Nat) := do
  tick
  if (← get) > 10 then throw "slow"
  else if n = 0 then pure (.inr 42) else pure (.inl (n - 1))

#guard obsC (SemB.cstep countStep (3, 0)) = some (.inl (2, 1))
#guard obsC (SemB.cstep countStep (0, 0)) = some (.inr (.inr 42, 1))
#guard obsC (SemB.cstep countStep (3, 10)) = some (.inr (.inl "slow", 11))
#guard obs (iterFuel countStep 5 3) 0 = some (.inr 42, 4)
#guard (iterFuel (SemB.cstep countStep) 5 (3, 0)).map fin = some (.inr 42, 4)
#guard obs (iterFuel countStep 20 15) 0 = some (.inl "slow", 11)
#guard obs (iterFuel countStep 3 3) 0 = none

/-! ## The run equations, instantiated -/

example (a : Nat) (s : Nat) : (pure a : M Nat).run s = pure (.ok a, s) := SemB.run_pure a s
example (s : Nat) : (throw "e" : M Nat).run s = pure (.error "e", s) := SemB.run_throw "e" s
/-- `run_bind` past a throw: the continuation is skipped and the state at the throw kept. -/
example (f : Nat → M Bool) : ((throw "e" : M Nat) >>= f).run 3 = pure (.error "e", 3) := by
  rw [SemB.run_bind, SemB.run_throw]; rfl
example (x : M Nat) (s : Nat) :
    (Nat.succ <$> x).run s = (fun p => (p.1.map Nat.succ, p.2)) <$> x.run s :=
  SemB.run_map _ x s
example (s : Nat) : (stuck : M Nat).run s = stuck := SemB.run_stuck s

/-- The loop's run from a state is the least fixpoint of its step on pairs. -/
example (n s : Nat) : (iter countStep n).run s = iter (SemB.cstep countStep) (n, s) :=
  SemB.run_iter countStep n s

/-- "If the run from state `0` ends with `p`, then `R`" is admissible on `M`: it is on the
flat `Option` base, where `none` satisfies it. -/
example (p : Except String Nat × Nat) (R : Prop) :
    admissible (fun x : M Nat => x.run 0 = some p → R) :=
  SemB.adm_run (Q := fun z => z = some p → R)
    (admissible_flatOrder (b := none) (fun z => z = some p → R) fun h => nomatch h) 0

/-! ## Fixing a reader -/

/-- The countdown, with its start read from the reader. -/
def readStep : Option Nat → ReaderT Nat M (Option Nat ⊕ Nat)
  | none => do let n ← read; pure (.inl (some n))
  | some 0 => pure (.inr 42)
  | some (n + 1) => do liftM (m := M) tick; pure (.inl (some n))

#guard obs ((iterFuel readStep 5 none).run 3) 0 = some (.inr 42, 3)
#guard obs (iterFuel (fun s => (readStep s).run 3) 5 none) 0 = some (.inr 42, 3)

example (k : Nat) (s : Option Nat) (r : Nat) :
    (iterFuel readStep k s).run r = iterFuel (fun s => (readStep s).run r) k s :=
  _root_.ReaderT.run_iterFuel readStep r k s

/-- A triple over a reader, proved at each reader value: `read` returns the reader value. -/
example : Triple (read : ReaderT Nat Option Nat) (fun _ => True) (fun a r => a = r)
    (fun _ => False) :=
  (_root_.ReaderT.triple_run_iff _ _ _ _).mpr fun _ => ⟨fun _ => rfl⟩

/-! ## The log base `LogBase Nat` -/

/-- `SemB` over a base that logs events in its own state. -/
abbrev L := SemB String Nat (LogBase Nat)

/-- Log `n` in the base, then count a step in the state of `SemB`. -/
def logTick (n : Nat) : L Unit := do
  monadLift (modify (· ++ [n]) : LogBase Nat Unit)
  modify (· + 1)

/-- A run from state `s` and log `h`, observed: result or outcome, state, log. -/
def obsL {α : Type} (x : L α) (s : Nat) (h : List Nat) :
    Option ((String ⊕ α) × Nat × List Nat) :=
  (x.run s h).map fun ((r, s'), h') => (ofExcept r, s', h')

/-- Log `n`, then accept small numbers and throw on the others. -/
def smallL (n : Nat) : L Nat := do
  logTick n
  if n < 3 then pure n else throw "big"

#guard obsL (smallL 2) 0 [9] = some (.inr 2, 1, [9, 2])
#guard obsL (smallL 5) 0 [] = some (.inl "big", 1, [5])
#guard obsL ((throw "x" : L Nat) >>= fun _ => logTick 1) 4 [7] = some (.inl "x", 4, [7])
#guard obsL ((· * 2) <$> smallL 1) 0 [] = some (.inr 2, 1, [1])

/-- The countdown, logging each loop state. -/
def countStepL (n : Nat) : L (Nat ⊕ Nat) := do
  logTick n
  if (← get) > 10 then throw "slow"
  else if n = 0 then pure (.inr 42) else pure (.inl (n - 1))

/-- A result of the step on pairs from the log `h`, observed. -/
def obsCL (y : Option (((Nat × Nat) ⊕ (Except String Nat × Nat)) × List Nat)) :
    Option (((Nat × Nat) ⊕ ((String ⊕ Nat) × Nat)) × List Nat) :=
  y.map fun (c, h) => (Sum.map id fin c, h)

#guard obsCL (SemB.cstep countStepL (3, 0) []) = some (.inl (2, 1), [3])
#guard obsCL (SemB.cstep countStepL (0, 0) [5]) = some (.inr (.inr 42, 1), [5, 0])
#guard obsCL (SemB.cstep countStepL (3, 10) []) = some (.inr (.inl "slow", 11), [3])
#guard obsL (iterFuel countStepL 5 3) 0 [] = some (.inr 42, 4, [3, 2, 1, 0])
#guard obsL (iterFuel countStepL 3 3) 0 [] = none

example (a s : Nat) : (pure a : L Nat).run s = pure (.ok a, s) := SemB.run_pure a s
example (s : Nat) : (throw "e" : L Nat).run s = pure (.error "e", s) := SemB.run_throw "e" s
/-- `run_bind` past a throw: the continuation, which would log, is skipped. -/
example (h : List Nat) : ((throw "e" : L Nat) >>= fun _ => logTick 1).run 3 h = some ((.error "e", 3), h) := by
  rw [SemB.run_bind, SemB.run_throw]; rfl
example (x : L Nat) (s : Nat) :
    (Nat.succ <$> x).run s = (fun p => (p.1.map Nat.succ, p.2)) <$> x.run s :=
  SemB.run_map _ x s
example (s : Nat) : (stuck : L Nat).run s = stuck := SemB.run_stuck s

example (n s : Nat) : (iter countStepL n).run s = iter (SemB.cstep countStepL) (n, s) :=
  SemB.run_iter countStepL n s

/-- "If the run from state `0` and log `[]` ends with `p`, then `R`" is admissible on `L`: it
is on the base, pointwise in the log and flat in `Option`. -/
example (p : (Except String Nat × Nat) × List Nat) (R : Prop) :
    admissible (fun x : L Nat => x.run 0 [] = some p → R) :=
  SemB.adm_run (Q := fun z : LogBase Nat _ => z [] = some p → R)
    (admissible_apply (β := fun _ : List Nat => Option ((Except String Nat × Nat) × List Nat))
      (fun _ z => z = some p → R) []
      (admissible_flatOrder (b := none) (fun z => z = some p → R) fun h => nomatch h)) 0

end FVM.Tests.Core.Machine.Stack
