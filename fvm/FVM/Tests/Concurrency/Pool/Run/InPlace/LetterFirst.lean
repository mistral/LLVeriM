import FVM.Libraries.Concurrency.Pool.Run.InPlace.LetterFirst
import FVM.Tests.Concurrency.Pool.Run.InPlace

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Run.InPlace.LetterFirst`

* **The same run**: on the toy language (`FVM.Tests.Concurrency.Pool.Toy`), whose errors are all of
  kind `ub`, the letter-first run in place of a writer beside a reader, of a main thread that
  spawns, then joins, two threads, of a thread blocked on a condition, of a main thread that faults
  beside a child that runs on, with and without a cap, under sixteen seeds, has the events, the
  stop, the memory, the threads' results and the first fault of the executable letter-first run
  (`LetterFirst.runExecIn_eq` applied to a program with no memory events and an observer that reads
  the scheduler's pick, the step index and the count of events, and checked by running); a finished
  executable letter-first run, and a finished run in place, its end hollowed, are the letter-first
  run (`LetterFirst.runExec_done`, `LetterFirst.runExecIn_done`). Over the
  array memory, the workers of `FVM.Tests.Concurrency.Pool.Run.InPlace` fill the memory alike in
  both runs, and their threads' states, filled (`Cfg.fill`), are the same, under eight seeds.
* **In place**: over the array memory of `FVM.Tests.Core.Memory.InPlace`, whose store is installed
  in place by its `@[csimp]` lemma, the probing workers of `FVM.Tests.Concurrency.Pool.Run.InPlace`
  count the stores that left the memory's array where it was. Run in place, every store of every
  thread does, under seed `0` and under a seeded schedule, also with an observer that reads the
  scheduler's pick before each step; run by `LetterFirst.runExec`, none does. With the first worker
  faulting at once, silenced, every other store does but one: the first fault keeps the
  configuration its move left, so the next store copies the memory. The run creates its
  configuration itself.
-/

namespace FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.Run.InPlace

/-- What an observer reads of a letter-first run's state before its step: the thread the scheduler
picks, the step index and the count of events so far. -/
def pick {σ μ ε E C R : Type} (po : POrc) (s : LetterFirst.State σ μ ε E C R) :
    Option Tid × Nat × Nat :=
  (s.ready[po.sched s.n % s.ready.length]?, s.n, s.len)

/-- The observer `pick` reads a state as its hollow form does. -/
theorem pick_hollow {σ μ ε E C R M : Type} (p : Prog σ μ ε E C R M) (blank : μ) (po : POrc)
    (s : LetterFirst.State σ μ ε E C R) : pick po (s.hollow p blank) = pick po s := by
  simp only [pick, LetterFirst.State.ready_hollow, LetterFirst.State.hollow_n,
    LetterFirst.State.hollow_len]

/-! ## The same run -/

section Toy

open FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- The letter-first run in place of the toy program `pr` is its executable letter-first run,
hollowed, with the same observer's accumulator: a program with no memory events reads them through
the summary `()`. -/
example (pr : Prog TM TM TErr Nat Ctl Nat Unit) (h : pr.ext = fun _ _ => []) (po : POrc)
    (cap : Option Nat) (fuel : Nat) {O : Type}
    (tap : O → Option Tid × Nat × Nat → List (Ev Nat Unit) → O) (o : O)
    (k : Cfg TM TM Nat Ctl Nat) :
    LetterFirst.runExecIn pr po mem₀ (fun _ => ()) (fun _ _ => []) cap fuel (pick po) tap o k =
      Prod.map (LetterFirst.haltHollow pr mem₀) id
        (LetterFirst.runExec pr po cap fuel (pick po) tap o k) :=
  LetterFirst.runExecIn_eq (fun m m' => by rw [h]) po cap fuel (pick_hollow pr mem₀ po) tap o k

/-- A finished executable letter-first run of the toy program `pr` is its letter-first run, and so
is a finished letter-first run in place, its end hollowed. -/
example (pr : Prog TM TM TErr Nat Ctl Nat Unit) (h : pr.ext = fun _ _ => []) (po : POrc)
    (cap : Option Nat) (fuel : Nat) (k : Cfg TM TM Nat Ctl Nat) (out : Array (Ev Nat Unit))
    (e : LetterFirst.End TM TM TErr Nat Ctl Nat) :
    ((LetterFirst.runExec pr po cap fuel (pick po) (fun _ _ _ => ()) () k).1 = .done out e →
        LetterFirst.run pr po k cap = .ret out.toList e) ∧
      ((LetterFirst.runExecIn pr po mem₀ (fun _ => ()) (fun _ _ => []) cap fuel (pick po)
          (fun _ _ _ => ()) () k).1 = .done out e →
        ∃ e', LetterFirst.run pr po k cap = .ret out.toList e' ∧ e = e'.hollow pr mem₀) :=
  ⟨LetterFirst.runExec_done pr po cap fuel _ _ () k,
    LetterFirst.runExecIn_done (fun m m' => by rw [h]) po cap fuel _ _ () k⟩

/-- A toy letter-first run's ends. -/
abbrev THalt :=
  Exec.Halt (Ev Nat Unit) (LetterFirst.State TM TM TErr Nat Ctl Nat)
    (LetterFirst.End TM TM TErr Nat Ctl Nat)

/-- The four cells of block 0 of a toy memory. -/
def cells (m : TM) : List (Option Nat) := (List.range 4).map fun o => m.cell (0, o)

/-- What a letter-first run's end shows: its events, the fault that stopped it if any, whether it
was cut, its memory's cells, the threads' results, and its first fault: the thread, the fault,
the count of events, the step and the memory's cells the fault left. -/
def outcome : THalt → Option (List (Ev Nat Unit) × Option (Tid × Fault TErr) × Bool ×
    List (Option Nat) × List (Option Nat) ×
      Option (Tid × Fault TErr × Nat × Nat × List (Option Nat)))
  | .done evs e =>
    some (evs.toList, (match e.stop with | .ok () => none | .error f => some f), e.cut,
      cells e.st.cfg.mem, e.st.cfg.thr.map explore.results,
      e.st.first.map fun f => (f.tid, f.fault, f.len, f.step, cells f.cfg.mem))
  | _ => none

/-- Whether the letter-first run in place and the executable letter-first run of `pr` from `k` at
seed `N`, under the cap `cap`, end alike, the observer `pick` folding the same. -/
def same (pr : Prog TM TM TErr Nat Ctl Nat Unit) (cap : Option Nat) (N : Nat)
    (k : Cfg TM TM Nat Ctl Nat) : Bool :=
  let po := POrc.ofSeed N
  let tap := fun (acc : List (Option Tid × Nat × Nat)) x (_ : List (Ev Nat Unit)) => x :: acc
  let a := LetterFirst.runExecIn pr po mem₀ (fun _ => ()) (fun _ _ => []) cap 100 (pick po) tap [] k
  let b := LetterFirst.runExec pr po cap 100 (pick po) tap [] k
  match outcome a.1, outcome b.1 with
  | some (l, f, c, m, rs, ff), some (l', f', c', m', rs', ff') =>
    decide (l = l') && decide (f = f') && c == c' && decide (m = m') && decide (rs = rs') &&
      decide (ff = ff') && decide (a.2 = b.2)
  | _, _ => false

/-- The main thread stores out of block 0's cells; its child emits register 0, then stores `1` at
cell 0. -/
def faulting : Cfg TM TM Nat Ctl Nat := start [[.st 9 1], [.out 0, .st 0 1]]

/-- The main thread emits register 0 then stores out of bounds; its child stores `5` at cell 1,
loads it into register 0 and emits it. -/
def faultingLate : Cfg TM TM Nat Ctl Nat := start [[.out 0, .st 9 1], [.st 1 5, .ld 0 1, .out 0]]

#guard (List.range 16).all fun N => same prog none N writerReader
#guard (List.range 16).all fun N => same prog none N spawnJoin
#guard (List.range 16).all fun N => same prog none N detaching
#guard (List.range 16).all fun N => same progB none N flagged
#guard (List.range 16).all fun N => same prog none N faulting
#guard (List.range 16).all fun N => same prog none N faultingLate
#guard (List.range 16).all fun N => same prog (some 1) N faultingLate
-- the first fault is in the run: the main thread's, after which the child runs on
#guard match outcome (LetterFirst.runExecIn prog (POrc.ofSeed 0) mem₀ (fun _ => ())
    (fun _ _ => []) none 100 (fun _ => ()) (fun _ _ _ => ()) () faulting).1 with
  | some (_, none, false, _, _, some (t, _, _, _, _)) => t == .root
  | _ => false

end Toy

section Array

open FVM.Tests.Core.Memory.InPlace

/-- The workers' letter-first runs' ends. -/
abbrev WHalt :=
  Exec.Halt (Ev Unit Unit) (LetterFirst.State St AM AErr Unit Nat Unit)
    (LetterFirst.End St AM AErr Unit Nat Unit)

/-- What a workers' letter-first run shows of its end: its events and, when it finished, whether a
fault stopped it, its memory and its threads' states filled (`Cfg.fill`). -/
def seen (h : WHalt) : Array (Ev Unit Unit) × Option (Bool × AM × List St) :=
  match h with
  | .done evs e =>
    (evs, some (e.stop matches .ok (), e.st.cfg.mem,
      (e.st.cfg.fill (workers 5)).thr.map (·.st)))
  | .outOfFuel evs _ => (evs, none)
  | .stuck evs => (evs, none)

/-- The letter-first run in place of three workers of four stores, and their executable
letter-first run, at seed `N`. -/
def both (N : Nat) : WHalt × WHalt :=
  ((LetterFirst.runExecIn (workers 5) (POrc.ofSeed N) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) none 100
      (fun _ => ()) (fun _ _ _ => ()) () (crew 5 3 4)).1,
    (LetterFirst.runExec (workers 5) (POrc.ofSeed N) none 100 (fun _ => ()) (fun _ _ _ => ()) ()
      (crew 5 3 4)).1)

-- both runs fill the memory with every store, and end alike
#guard (List.range 8).all fun N =>
  let (a, b) := both N
  seen a == seen b && match seen a with
    | (_, some (true, m, _)) => decide (m = ⟨#[0, 1, 2, 3, 0]⟩)
    | _ => false

/-- How many of the stores of `t` workers of `w` stores each, beside a memory of `n` cells, left the
array where it was, at seed `N`: run in place (`inPlace`), with the observer `pick` (`observed`) or
none, or by `LetterFirst.runExec`. -/
unsafe def stays (inPlace observed : Bool) (N n t w : Nat) : String :=
  let fuel := t * (w + 1) + 1
  let po := POrc.ofSeed N
  let r : WHalt :=
    if inPlace then
      if observed then
        (LetterFirst.runExecIn (workersProbe n) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) none fuel
          (pick po) (fun c x _ => if x.1.isSome then c + 1 else c) 0 (crew n t w)).1
      else
        (LetterFirst.runExecIn (workersProbe n) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) none fuel
          (fun _ => ()) (fun _ _ _ => ()) () (crew n t w)).1
    else
      (LetterFirst.runExec (workersProbe n) po none fuel (fun _ => ()) (fun _ _ _ => ()) ()
        (crew n t w)).1
  match r with
  | .done _ e =>
    if e.stop matches .ok () then s!"{(e.st.cfg.thr.map (·.st.count)).sum}" else "fault"
  | _ => "no end"

/-- info: "of 2000 stores, in place: 2000, at seed 7: 2000, observed: 2000; runExec: 0" -/
#guard_msgs in
#eval s!"of 2000 stores, in place: {stays true false 0 64 4 500}, at seed 7: \
  {stays true false 7 64 4 500}, observed: {stays true true 7 64 4 500}; runExec: \
  {stays false false 7 64 4 500}"

/-- A probing worker's step, but the first worker stores past the memory's end at once: a fault
of kind `ub`, which silences it. -/
unsafe def workProbeFault (n : Nat) (i : Tid) (c : Nat) :
    SemM AErr St Unit (Next St AM Nat Unit) :=
  if i == Tid.root.child 0 then do access (.store n 0); pure (.done ()) else workProbe n i c

/-- The probing workers' program, the first worker faulting at once. -/
unsafe def workersProbeFault (n : Nat) : Prog St AM AErr Unit Nat Unit Unit :=
  { L := L, step := workProbeFault n }

/-- As `stays` at seed `0`, the first worker faulting at its first step, the others' stores
counted. -/
unsafe def staysFault (inPlace : Bool) (n t w : Nat) : String :=
  let fuel := t * (w + 1) + 1
  let po := POrc.ofSeed 0
  let r : WHalt :=
    if inPlace then
      (LetterFirst.runExecIn (workersProbeFault n) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) none
        fuel (fun _ => ()) (fun _ _ _ => ()) () (crew n t w)).1
    else
      (LetterFirst.runExec (workersProbeFault n) po none fuel (fun _ => ()) (fun _ _ _ => ()) ()
        (crew n t w)).1
  match r with
  | .done _ e =>
    if e.stop matches .ok () && e.st.first.isSome then
      s!"{(e.st.cfg.thr.map (·.st.count)).sum} of {(t - 1) * w}"
    else "no fault"
  | _ => "no end"

-- after the first fault, which keeps the configuration its move left, the next store copies the
-- memory once; every other store stays in place
/-- info: "after a fault, in place: 1499 of 1500; runExec: 0 of 1500" -/
#guard_msgs in
#eval s!"after a fault, in place: {staysFault true 64 4 500}; runExec: {staysFault false 64 4 500}"

end Array

end FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst
