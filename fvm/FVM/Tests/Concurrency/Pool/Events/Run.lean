import FVM.Libraries.Concurrency.Pool.Events.Run

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Events.Run`

The prefix of a stream, a causal model, decided on concrete logs, and its safety, a model that is
not past-determined, and the logged event of a step, error included, with its request renamed.
-/

namespace FVM.Tests.Concurrency.Pool.Events.Run

open FVM.Concurrency

#guard Run.pre (fun n => n * n) 4 == [0, 1, 4, 9]

/-- A handler on a counter: `add k` adds `k`, and fails past 10. -/
def add (k : Nat) (m : Nat) : Except String (Nat × Nat) :=
  if m + k ≤ 10 then .ok (m, m + k) else .error "overflow"

#guard (stepEvent (A := Unit) add 3 [] () 4).res.toOption == some 4
#guard match (stepEvent (A := Unit) add 9 [] () 4).res with
  | .error e => e == "overflow"
  | .ok _ => false
-- renaming the request keeps the result
#guard ((stepEvent (A := Unit) add 3 [] () 4).mapReq (· + 1)).req == 4
#guard ((stepEvent (A := Unit) add 3 [] () 4).mapReq (· + 1)).res.toOption == some 4

-- a causal model decides a concrete log: the one whose second event overflows is rejected
#guard decide (Causal (fun _ (e : Event Nat Nat String Unit) => e.res.isOk)
  (.fin [stepEvent add 3 [] () 0, stepEvent add 3 [] () 3]))
#guard !decide (Causal (fun _ (e : Event Nat Nat String Unit) => e.res.isOk)
  (.fin [stepEvent add 3 [] () 0, stepEvent add 9 [] () 3]))

/-- A causal model: no event's result is an error. -/
def noError : RunModel (Event Nat Nat String Unit) :=
  Causal fun _ e => e.res.isOk

/-- A causal model is a safety property. -/
example : IsSafety noError := pastDetermined_iff.1 ⟨_, fun _ => Iff.rfl⟩

/-- So its infinite runs are decided by their prefixes. -/
example (s : Nat → Event Nat Nat String Unit) :
    noError (.inf s) ↔ ∀ n, noError (.fin (Run.pre s n)) :=
  PastDetermined.inf_iff ⟨_, fun _ => Iff.rfl⟩ s

/-- "The log has even length" is not prefix-closed, so no per-event check decides it. -/
example : ¬ PastDetermined (E := Nat) fun
    | .fin L => L.length % 2 = 0
    | .inf _ => True :=
  not_pastDetermined fun h => absurd (h [0] [0] rfl) (by decide)

/-- Dependencies on earlier indices: accepted, and rejected when one points forward. -/
example : DepsEarlier id [[], [0], [0, 1]] := by decide
example : ¬ DepsEarlier id [[], [1]] := by decide

end FVM.Tests.Concurrency.Pool.Events.Run
