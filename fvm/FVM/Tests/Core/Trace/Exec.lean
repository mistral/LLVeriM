import FVM.Core.Trace.Exec

/-!
# Tests for `FVM.Core.Trace.Exec`

The fuelled loop on a counting step over `T Nat`: a run within its fuel ends with the events and
the result of the loop, its observer having seen every step; a run out of fuel stops at the
configuration it reached; a diverging step is reported as `stuck`. An observer that records the
summaries taken before each step sees them in order, and none of a step that diverged; an observer
that reads the whole configuration (`π := id`) ends as one that reads it through a summary, at
fuels 0 to 5. `loop_done` and `loop_outOfFuel` on the same step: a finished run is the fixpoint,
and a run out of fuel is a finite run of the step's event step. The compiled order, which no
theorem states: with a summary that keeps no part of the configuration, a step that writes an
array of the configuration writes it in place at every step, and with the configuration as the
summary it copies it at every step (`#guard_msgs` on an `#eval`, which reads the array's address
before and after each write in `unsafe` code).
-/

namespace FVM.Tests.Core.Trace.Exec

open FVM

/-- Count from `x` up to 3, emitting each value less than 3. -/
def count (x : Nat) : T Nat (Nat ⊕ Nat) :=
  if x < 3 then .ret [x] (.inl (x + 1)) else .ret [] (.inr x)

/-- A step that diverges at once, with no event. -/
def diverge (_ : Nat) : T Nat (Nat ⊕ Nat) := .div Str.empty

/-- An observer that counts the steps, with no summary. -/
def steps (n : Nat) (_ : Unit) (_ : List Nat) : Nat := n + 1

/-- The empty summary. -/
def noSummary (_ : Nat) : Unit := ()

/-- The summary of a configuration: whether it is even. -/
def even (x : Nat) : Bool := x % 2 == 0

/-- An observer that records the summaries it sees and the number of events of each step. -/
def note (o : List (Bool × Nat)) (p : Bool) (l : List Nat) : List (Bool × Nat) :=
  o ++ [(p, l.length)]

-- within its fuel: the loop's events and result, after four observed steps
#guard match Exec.loop count noSummary steps 10 #[] 0 0 with
  | (.done evs y, n) => evs == #[0, 1, 2] && y == 3 && n == 4
  | _ => false
-- out of fuel after two steps, at configuration 2
#guard match Exec.loop count noSummary steps 2 #[] 0 0 with
  | (.outOfFuel evs x, n) => evs == #[0, 1] && x == 2 && n == 2
  | _ => false
-- a diverging step is reported, not looped on
#guard match Exec.loop diverge noSummary steps 5 #[] 0 0 with
  | (.stuck evs, n) => evs.isEmpty && n == 0
  | _ => false

-- the summaries, taken before each step, in order
#guard match Exec.loop count even note 10 #[] [] 0 with
  | (.done evs y, o) =>
    evs == #[0, 1, 2] && y == 3 && o == [(true, 1), (false, 1), (true, 1), (false, 0)]
  | _ => false
#guard match Exec.loop count even note 2 #[] [] 0 with
  | (.outOfFuel evs x, o) => evs == #[0, 1] && x == 2 && o == [(true, 1), (false, 1)]
  | _ => false
-- a diverging step is reported, and its summary is not observed
#guard match Exec.loop diverge even note 5 #[] [] 0 with
  | (.stuck evs, o) => evs.isEmpty && o.isEmpty
  | _ => false
-- the whole configuration as the summary, read through `even` by the observer: the same ends
#guard (List.range 6).all fun n =>
  match Exec.loop count even note n #[] [] 0,
      Exec.loop count id (fun o x l => note o (even x) l) n #[] [] 0 with
  | (.done e y, o), (.done e' y', o') => e == e' && y == y' && o == o'
  | (.outOfFuel e x, o), (.outOfFuel e' x', o') => e == e' && x == x' && o == o'
  | (.stuck e, o), (.stuck e', o') => e == e' && o == o'
  | _, _ => false

/-- `loop_done` on `count`: a finished run is the loop's fixpoint. -/
example {n o y : Nat} {out : Array Nat}
    (h : Exec.loop count noSummary steps n #[] 0 0 = (.done out y, o)) :
    iter count 0 = .ret out.toList y := by
  obtain ⟨t, ht, hi⟩ := Exec.loop_done count noSummary steps n #[] 0 0 out y o h
  rw [hi]
  exact congrArg (fun l => (T.ret l y : T Nat Nat)) ht.symm

/-- `loop_outOfFuel` on `count`: a run out of fuel is a finite run of the step's event step. -/
example {n o x : Nat} {out : Array Nat}
    (h : Exec.loop count noSummary steps n #[] 0 0 = (.outOfFuel out x, o)) :
    (toTStep count).Star 0 out.toList x := by
  obtain ⟨t, ht, hs⟩ := Exec.loop_outOfFuel count noSummary steps n #[] 0 0 out x o h
  rw [ht]
  exact hs

/-! ## The compiled order: a step updates its configuration in place

The configuration is a cell index and an array. The first step creates the array of `n` zeros;
each later one writes a cell and emits whether the array stayed where it was. With a summary that
keeps no part of the configuration (the index), every write is in place; with the whole
configuration as the summary, every write copies the array. The address of an array is not a value
of the logic, so it is read by `unsafe` code, which only `#eval` runs. -/

/-- The address of an array (not a value of the logic). -/
@[noinline] unsafe def addrOf (a : @& Array Nat) : USize := ptrAddrUnsafe a

/-- Create the array of `n` zeros, then write each cell, emitting whether the array stayed where
it was, then end with the index. -/
unsafe def fill (n : Nat) (x : Nat × Array Nat) : T Bool ((Nat × Array Nat) ⊕ Nat) :=
  if x.2.size < n then .ret [] (.inl (0, Array.replicate n 0))
  else if x.1 < n then
    let p := addrOf x.2
    let a := x.2.set! x.1 1
    .ret [addrOf a == p] (.inl (x.1 + 1, a))
  else .ret [] (.inr x.1)

/-- How many of the `n` writes stayed in place, with the summary `π` and the observer `tap`. -/
unsafe def stayed {P : Type} (n : Nat) (π : Nat × Array Nat → P)
    (tap : Nat → P → List Bool → Nat) : String :=
  match Exec.loop (fill n) π tap (n + 2) #[] 0 (0, #[]) with
  | (.done evs _, _) => s!"{evs.toList.count true} of {evs.size}"
  | _ => "no end"

/-- info: "in place: 1000 of 1000 with the index as summary, 0 of 1000 with the configuration" -/
#guard_msgs in
#eval s!"in place: {stayed 1000 (·.1) fun k i _ => k + i} with the index as summary, \
  {stayed 1000 id fun k x _ => k + x.1} with the configuration"

end FVM.Tests.Core.Trace.Exec
