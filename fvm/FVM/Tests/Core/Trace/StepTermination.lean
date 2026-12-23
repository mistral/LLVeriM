import FVM.Core.Trace.StepTermination
import FVM.Core.Logic.Measure

/-!
# Tests for `FVM.Core.Trace.StepTermination`

Toy event steps, read as step sequences without the trace base:

* a countdown terminates, by the measure rule with its counter as the measure, and by the check;
  it then has no silent divergence and every activation that owes a return returns;
* a two-phase loop that counts `y` down and, when `y` is spent, lowers `x` and resets `y` to `2x`
  terminates by the measure rule at the lexicographic order (`Measure.lexNat`): the reset raises
  `y`, so no measure that only adds the two components decreases on it;
* a countdown that ends with the bad result `false` from an odd start: the check refutes it from
  `3` and proves it from `4`;
* a server, which emits forever, and a spin, which is silent forever: the check finds a lasso in
  each, so neither terminates, though the server never diverges silently;
* the check reports `unknown` when the fuel ends before the run halts or recurs, and the search for
  a lasso finds the first state that recurs, after a stem.
-/

namespace FVM.Tests.Core.Trace.StepTermination

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

/-- `while (n > 0) { call @tick(); n-- }` -/
def countdownSt : TStep Ev Nat Unit := fun n =>
  if n = 0 then ([], .inr ()) else ([.tick], .inl (n - 1))

/-- No result is bad. -/
abbrev none' : Unit → Prop := fun _ => False

/-- The countdown terminates from every state: the counter decreases on every step. -/
theorem countdown_terminates (n : Nat) : countdownSt.Terminates none' n :=
  TStep.terminates_of_measure (fun _ => True) id
    (fun x x' es _ h => by
      unfold countdownSt at h
      split at h
      · cases h
      · cases h; exact ⟨trivial, by simp only [id]; omega⟩)
    (fun _ _ _ _ _ => id) n trivial

/-- The check proves the same from `3`: the run halts within five steps. -/
example : countdownSt.check 5 3 = .halts () := rfl

example : countdownSt.Terminates none' 3 := TStep.terminates_of_check (fuel := 5) rfl id

/-- A terminating countdown reaches no silent divergence. -/
example (n : Nat) : ¬ countdownSt.ReachesSilentDiv n :=
  (countdown_terminates n).not_reachesSilentDiv

/-- Every activation that owes a return returns, for any depths and requirements. -/
example (n : Nat) (dep : Nat → Nat) (owesReturn : Nat → Nat → Prop) :
    ¬ countdownSt.ActNoReturn dep owesReturn none' n :=
  (countdown_terminates n).not_actNoReturn dep

/-- Termination is the absence of divergence and of a bad halt. -/
example (n : Nat) : ¬ countdownSt.Diverges n :=
  (TStep.terminates_iff.mp (countdown_terminates n)).1

/-! ## A two-phase loop -/

/-- `while (x > 0 || y > 0) { if (y > 0) y-- else { x--; y = 2 * x } }` -/
def twoPhaseSt : TStep Ev (Nat × Nat) Unit := fun (x, y) =>
  if 0 < y then ([], .inl (x, y - 1))
  else if 0 < x then ([.tick], .inl (x - 1, 2 * (x - 1)))
  else ([], .inr ())

/-- The two-phase loop terminates from every state, at the lexicographic order on `(x, y)`. -/
theorem twoPhase_terminates (p : Nat × Nat) : twoPhaseSt.Terminates none' p :=
  TStep.terminates_of_measure_wf Measure.lexNat_wf (fun _ => True) id
    (fun ⟨x, y⟩ x' es _ h => by
      by_cases hy : 0 < y
      · simp only [twoPhaseSt, hy, ite_true, Prod.mk.injEq, Sum.inl.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨trivial, Measure.lexNat_right (by omega)⟩
      · by_cases hx : 0 < x
        · simp only [twoPhaseSt, hy, hx, ite_true, ite_false, Prod.mk.injEq, Sum.inl.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨trivial, Measure.lexNat_left (by omega)⟩
        · simp [twoPhaseSt, hy, hx] at h)
    (fun _ _ _ _ _ => id) p trivial

example : twoPhaseSt.check 20 (2, 1) = .halts () := rfl

/-! ## A bad result -/

/-- `while (n > 1) n -= 2; return n == 0`: the result `false` is bad. -/
def paritySt : TStep Ev Nat Bool := fun n =>
  if 1 < n then ([], .inl (n - 2)) else ([], .inr (n == 0))

/-- From `3` the run halts with `false`: the check refutes termination. -/
example : paritySt.check 5 3 = .halts false := rfl

example : ¬ paritySt.Terminates (· = false) 3 :=
  TStep.not_terminates_of_check_bad (fuel := 5) rfl rfl

/-- From `4` it halts with `true`: the check proves termination. -/
example : paritySt.Terminates (· = false) 4 := TStep.terminates_of_check (fuel := 5) rfl (by decide)

/-! ## Runs that never end -/

/-- `L0: call @puts(); br L0` -/
def serverSt : TStep Ev Unit Empty := fun _ => ([.puts], .inl ())

/-- `L0: br L0` -/
def spinSt : TStep Ev Unit Empty := fun _ => ([], .inl ())

/-- The server's state recurs after one step: a lasso with no stem. -/
example : serverSt.check 3 () = .lasso 0 1 := rfl

/-- So it does not terminate, events or not... -/
example : ¬ serverSt.Terminates (fun _ => False) () :=
  TStep.not_terminates_of_check_lasso (fuel := 3) (lead := 0) (n := 1) rfl

/-- ...though it never diverges silently: every step emits. -/
example : ¬ serverSt.ReachesSilentDiv () :=
  TStep.not_reachesSilentDiv_of_measure serverSt (fun _ => True) (fun _ => 0)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ h => by simp [serverSt] at h) () trivial

example : ¬ spinSt.Terminates (fun _ => False) () :=
  TStep.not_terminates_of_check_lasso (fuel := 2) (lead := 0) (n := 1) rfl

/-- `n = 3; L0: if n > 0 { n-- } else { L1: br L1 }`: three steps of stem, then a cycle of one. -/
def stemSt : TStep Ev Nat Empty := fun n => ([], .inl (n - 1))

example : stemSt.check 6 3 = .lasso 3 1 := rfl

/-- With too little fuel, the check finds neither a halt nor a lasso. -/
example : (match stemSt.check 3 3 with | .unknown => true | _ => false) = true := rfl

example : (match countdownSt.check 2 3 with | .unknown => true | _ => false) = true := rfl

/-- The re-check rejects a pair that is not a lasso. -/
example : stemSt.lassoOK 3 1 1 = false := rfl

example : stemSt.lassoOK 3 3 1 = true := rfl

end FVM.Tests.Core.Trace.StepTermination
