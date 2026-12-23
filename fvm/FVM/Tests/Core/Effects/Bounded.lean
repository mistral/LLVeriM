import FVM.Core.IterMorph
import FVM.Core.Iteration.Fuel
import FVM.Core.Machine.View
import FVM.Core.Machine.Bounded
import FVM.Core.Trace.View
import FVM.Core.Trace.Stack
import FVM.Core.Effects.Bounded
import FVM.Core.Effects.Erase
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.Bounded`

At `SemM String Unit Nat`, the bounded checks of `FVM.Core.Machine.Bounded` lifted to every oracle
(docs: bases, "One theorem on four monads"): fix the oracles (`SemM.run_eq_semB`,
`ReaderT.run_iterFuel`, `ReaderT.run_iter`, `ReaderT.triple_run_iff`), read the run from the empty
history (`T.view_nil_eq_some`), apply the `SemB` theorem. A bug found by a bounded run is a bug of
the loop (`bounded_bug_real`, lifted, then by `rfl` on the unrolling); a total-correctness triple of
the unrolling, by `vcgen` with no invariant through `SemM.stuck_spec`, is the loop's triple
(`SemB.iter_of_iterFuel_total`, lifted); `SemM.run_stuck` is checked on the same monad.

The generic theorems are also used directly at the two bases of `SemM` and `LogM` at fixed oracles:
the trace base `T` (the monad `SemT`, view from a history) and the log base `LogBase Nat` (`LogM` at
fixed oracles, view by the `StateT` lift).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Bounded

open FVM

abbrev M := SemM String Unit Nat

/-- Emits `i`, throws at `bad`, exits at `n`. -/
def countStep (n bad : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  SemM.emit i
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

/-- **The lift of a bounded check**: `SemB.bounded_bug_real` at every oracle. In each `rw`, the
first two rewrites fix the oracles and the third reads the run from the empty history. -/
theorem bounded_bug_real {S R : Type} {step : S → M (S ⊕ R)} {k : Nat} {s : S} {o : Orc}
    {l : List Nat} {e : String} (h : (iterFuel step k s).run o () = .ret l (.error e, ())) :
    (iter step s).run o () = .ret l (.error e, ()) := by
  rw [SemM.run_eq_semB, _root_.ReaderT.run_iterFuel, ← T.view_nil_eq_some] at h
  rw [SemM.run_eq_semB, _root_.ReaderT.run_iter, ← T.view_nil_eq_some]
  exact SemB.bounded_bug_real h

/-- The bounded run throws at `2` after three events: so does the loop. -/
example : (iter (countStep 10 2) 0).run Orc.zero () = .ret [0, 1, 2] (.error "ub", ()) :=
  bounded_bug_real (k := 3) rfl

/-- The unwinding assertion: a total triple of four unrollings, by `vcgen` without an invariant;
its divergence postcondition `False` says the bound covers every run. -/
theorem fuel_total :
    ⦃ fun (_ : Orc) (_ : Unit) (h : List Nat) => h = [] ⦄ iterFuel (countStep 3 100) 4 0
    ⦃ fun r _ _ h => r = 3 ∧ h = [0, 1, 2, 3];
      ((fun _ _ _ => False, DivPost.total) : SemM.EPost String Unit Nat) ⦄ := by
  simp only [iterFuel, countStep]
  vcgen [kont]
  all_goals simp_all

/-- Hence the loop is totally correct: `SemB.iter_of_iterFuel_total`, lifted through the triples at
every oracle. -/
example : ⦃ fun (_ : Orc) (_ : Unit) (h : List Nat) => h = [] ⦄ iter (countStep 3 100) 0
    ⦃ fun r _ _ h => r = 3 ∧ h = [0, 1, 2, 3];
      ((fun _ _ _ => False, DivPost.total) : SemM.EPost String Unit Nat) ⦄ := by
  refine (_root_.ReaderT.triple_run_iff _ _ _ _).mpr fun o => ?_
  have ho := (_root_.ReaderT.triple_run_iff _ _ _ _).mp fuel_total o
  rw [_root_.ReaderT.run_iterFuel] at ho
  rw [_root_.ReaderT.run_iter]
  exact SemB.iter_of_iterFuel_total _ 4 0 _ _ _ _ ho

example : (stuck : M Nat).run Orc.zero () = .div Str.empty := SemM.run_stuck _ _

/-! ## The generic theorems at the trace base, at fixed oracles -/

/-- The monad inside the oracle reader: `SemM` at fixed oracles. -/
abbrev MT := SemT String Unit Nat

/-- The exception postcondition of `MT`: one predicate per outcome, and the divergence one. -/
abbrev EPT := (String → Unit → List Nat → Prop) × DivPost Nat

/-- `countStep`, written at fixed oracles. -/
def countStepT (n bad : Nat) (i : Nat) : MT (Nat ⊕ Nat) := do
  SemT.emit i
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

/-- The view of `T` from the empty history: the end position is the trace. -/
example : view ((iter (countStepT 10 2) 0).run ()) ([] : List Nat) =
    some ((.error "ub", ()), [0, 1, 2]) :=
  SemB.bounded_bug_real (k := 3) rfl

/-- ... and from a history, which the trace extends. -/
example : view ((iter (countStepT 10 2) 0).run ()) [7] = some ((.error "ub", ()), [7, 0, 1, 2]) :=
  SemB.bounded_bug_real (k := 3) rfl

/-- The unwinding assertion at `T`, whose `ResultView.Logic.total` is `DivPost.total`: `vcgen`
on four unrollings, through `SemT.emit_spec` and `SemT.stuck_spec`. -/
theorem traceFuel_total :
    ⦃ fun (_ : Unit) (h : List Nat) => h = [] ⦄ iterFuel (countStepT 3 100) 4 0
    ⦃ fun r _ h => r = 3 ∧ h = [0, 1, 2, 3];
      ((fun _ _ _ => False, DivPost.total) : EPT) ⦄ := by
  simp only [iterFuel, countStepT]
  vcgen [kont]
  all_goals simp_all

example : ⦃ fun (_ : Unit) (h : List Nat) => h = [] ⦄ iter (countStepT 3 100) 0
    ⦃ fun r _ h => r = 3 ∧ h = [0, 1, 2, 3];
      ((fun _ _ _ => False, DivPost.eventful) : EPT) ⦄ :=
  SemB.iter_of_iterFuel_total _ 4 0 _ _ _ _ traceFuel_total

/-! ## The generic theorems at `LogM`, through the `StateT` lift -/

/-- The erased monad: `LogM` over the log base `LogBase Nat`, the log in the base's state. -/
abbrev LM := LogM String Unit Nat

/-- `countStep` over `LogM`: the event is appended to the log. -/
def countStepL (n bad : Nat) (i : Nat) : LM (Nat ⊕ Nat) := do
  LogM.emit i
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

/-- At fixed oracles `LogM` is `SemB` over the log base `LogBase Nat`: the bounded bug of the `LogM`
loop, with its log, at the lifted view. -/
example : view ((ReaderT.run (iter (countStepL 10 2) 0) Orc.zero).run ()) (([] : List Nat), ()) =
    some ((.error "ub", ()), ([0, 1, 2], ())) := by
  rw [_root_.ReaderT.run_iter]
  exact SemB.bounded_bug_real (k := 3) rfl

/-- Four unrollings halt from every state and log: at each oracle they are the loop. -/
example (o : Orc) :
    iter (fun i => ReaderT.run (countStepL 3 100 i) o) 0 =
      iterFuel (fun i => ReaderT.run (countStepL 3 100 i) o) 4 0 :=
  SemB.iter_eq_iterFuel_of_ret fun _ _ => Option.some_ne_none _

end FVM.Tests.Core.Effects.Bounded
