import FVM.Libraries.Concurrency.Pool.Run.InPlace
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Tests.Concurrency.Pool.Toy
import FVM.Tests.Core.Memory.InPlace

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Run.InPlace`

* **The same run**: on the toy language (`FVM.Tests.Concurrency.Pool.Toy`), the run in place of a
  writer beside a reader, of a main thread that spawns, then joins, two threads, of a main thread
  that detaches the thread it spawned and then itself, and of a thread blocked on a condition, under
  sixteen seeds, has the events, the fault and the threads' results of the executable run
  (`runExecIn_eq` applied to a program with no memory events, and checked by running).
* **What it serves**: a finished run in place is reachable (`runExecIn_sound`); a replay records
  the same answers off a hollow configuration (`Cfg.get_map_st_hollow`); over the array memory, the
  events, outcome and memory of the run in place are those of the executable run
  (`runExecIn_serves`), it finishes or stops exactly when the executable run does
  (`runExecIn_done_iff`, `runExecIn_stuck_iff`), their ends filled are equal (`runExecIn_fill`),
  a thread's state as the pool gives it, its history and its store count read the same off a hollow
  configuration (`Cfg.stateOf_hollow`, `Cfg.hist_hollow`, `Cfg.get_map_st_hollow`), and the
  threads' states filled (`Cfg.fill`) of both runs are the same under eight seeds,
  while unfilled they differ in their memory components only; filling is hollowing with the shared
  memory (`Cfg.fill_eq_hollow`), and a run in place resumed from its end out of fuel is the
  executable run resumed from its end, hollowed (`runExecIn_hollow`), and so ends with its memory.
* **In place**: over the array memory of `FVM.Tests.Core.Memory.InPlace`, whose store is installed
  in place by its `@[csimp]` lemma, worker threads each store into the memory many times. Each store
  reads the address of the memory's array before and after it, in `unsafe` code that only `#eval`
  runs, and counts in its thread's state the stores that left the array where it was. Run in place,
  every store of every thread does, under seed `0` (the first thread that can move) and under a
  seeded schedule; run by `runExec`, none does. The run creates its configuration itself.
-/

namespace FVM.Tests.Concurrency.Pool.Run.InPlace

open FVM FVM.Memory FVM.Concurrency

/-! ## The same run -/

section Toy

open FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- The run in place of the toy program `pr` is its executable run, hollowed: a program with no
memory events reads them through the summary `()`. -/
example (pr : Prog TM TM TErr Nat Ctl Nat Unit) (h : pr.ext = fun _ _ => []) (po : POrc)
    (fuel : Nat) (k : Cfg TM TM Nat Ctl Nat) :
    runExecIn pr po mem₀ (fun _ => ()) (fun _ _ => []) fuel k =
      haltHollow pr mem₀ (runExec pr po fuel k) :=
  runExecIn_eq (fun m m' => by rw [h]) po fuel k

/-- What a run's end shows: its events, its fault if any, and the threads' results. -/
def outcome : Exec.Halt (Ev Nat Unit) (Nat × Cfg TM TM Nat Ctl Nat) (Out TM TM TErr Nat Ctl Nat) →
    Option (List (Ev Nat Unit) × Option (Tid × Fault TErr) × List (Option Nat))
  | .done evs (r, k) =>
    some (evs.toList, (match r with | .ok () => none | .error f => some f),
      k.thr.map explore.results)
  | _ => none

/-- Whether the run in place and the executable run of `pr` from `k` at seed `N` end alike. -/
def same (pr : Prog TM TM TErr Nat Ctl Nat Unit) (N : Nat) (k : Cfg TM TM Nat Ctl Nat) : Bool :=
  let a := outcome (runExecIn pr (POrc.ofSeed N) mem₀ (fun _ => ()) (fun _ _ => []) 100 k)
  let b := outcome (runExec pr (POrc.ofSeed N) 100 k)
  match a, b with
  | some (l, f, rs), some (l', f', rs') => decide (l = l') && decide (f = f') && decide (rs = rs')
  | _, _ => false

/-- Data then a flag, beside a reader of the flag then the data. -/
def writerReader : Cfg TM TM Nat Ctl Nat := start [[.st 0 1, .st 1 1], [.ld 0 1, .ld 1 0, .out 0]]

/-- A main thread that spawns two threads, a writer and an emitter, then joins both. -/
def spawnJoin : Cfg TM TM Nat Ctl Nat :=
  start [[.spawn 2 [.st 0 1, .st 1 1], .spawn 3 [.ld 0 0, .out 0], .join 0 2, .join 1 3]]

/-- A main thread that spawns a writer, detaches it and detaches itself. -/
def detaching : Cfg TM TM Nat Ctl Nat :=
  start [[.spawn 2 [.st 0 1], .detach 2, .detachSelf, .st 1 1]]

/-- A thread blocked until another sets a flag. -/
def flagged : Cfg TM TM Nat Ctl Nat := start [[.wait 2, .ld 1 3], [.st 3 5, .st 2 1]]

#guard (List.range 16).all fun N => same prog N writerReader
#guard (List.range 16).all fun N => same prog N spawnJoin
#guard (List.range 16).all fun N => same prog N detaching
#guard (List.range 16).all fun N => same progB N flagged

/-- A finished run in place of the toy program `pr` is reachable, at a configuration its end
hollows. -/
example (pr : Prog TM TM TErr Nat Ctl Nat Unit) (h : pr.ext = fun _ _ => []) (po : POrc)
    (fuel : Nat) (k k' : Cfg TM TM Nat Ctl Nat) (out : Array (Ev Nat Unit))
    (r : Except (Tid × Fault TErr) Unit)
    (hr : runExecIn pr po mem₀ (fun _ => ()) (fun _ _ => []) fuel k = .done out (r, k')) :
    ∃ k₁, StepResultSound pr po k [] out.toList (.inr (r, k₁)) ∧ k' = k₁.hollow pr mem₀ :=
  runExecIn_sound (fun m m' => by rw [h]) po fuel k hr

end Toy

/-- A replay records the same answers off a hollow configuration: a thread's oracle counters are
not in the memory component. -/
example {σ μ ε E C R M : Type} (p : Prog σ μ ε E C R M) (blank : μ) (tk : σ → Ticks)
    (hT : p.TickLocal tk) (po : POrc) (k : Cfg σ μ E C R) :
    po.record tk (k.hollow p blank) = po.record tk k := by
  funext t
  simp only [POrc.record, Cfg.ticksOf, Cfg.get_map_st_hollow p blank tk hT.set]

/-! ## In place -/

section Array

open FVM.Tests.Core.Memory.InPlace

/-- A worker's step at control `c`, the stores it has left: a store of `c` into cell `c % n` by
the language's access function, whose form in place its `@[csimp]` lemma installs. -/
def work (n : Nat) (_ : Tid) : Nat → SemM AErr St Unit (Next St AM Nat Unit)
  | 0 => pure (.done ())
  | c + 1 => do access (.store (c % n) c); pure (.cont c)

/-- The workers' program. -/
def workers (n : Nat) : Prog St AM AErr Unit Nat Unit Unit := { L := L, step := work n }

/-- `t` workers of `w` stores each, beside a memory of `n` cells. -/
def crew (n t w : Nat) : Cfg St AM Unit Nat Unit :=
  { mem := ⟨Array.replicate n 0⟩,
    thr := (List.range t).map fun j =>
      { id := Tid.root.child j, st := ⟨⟨#[]⟩, 0⟩, status := .run w } }

-- the run in place ends as the executable run: every store made, the same memory
#guard match runExecIn (workers 5) (POrc.ofSeed 3) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) 100
    (crew 5 3 4) with
  | .done _ (.ok (), k) => decide (k.mem = ⟨#[0, 1, 2, 3, 0]⟩)
  | _ => false
#guard match runExec (workers 5) (POrc.ofSeed 3) 100 (crew 5 3 4) with
  | .done _ (.ok (), k) => decide (k.mem = ⟨#[0, 1, 2, 3, 0]⟩)
  | _ => false

/-- The workers' pool runs' ends. -/
abbrev WHalt :=
  Exec.Halt (Ev Unit Unit) (Nat × Cfg St AM Unit Nat Unit) (Out St AM AErr Unit Nat Unit)

/-- What a run shows of its end: its events and, when it finished, its outcome and memory. -/
def seen : WHalt → Array (Ev Unit Unit) × Option (Except (Tid × Fault AErr) Unit × AM)
  | .done evs (r, k) => (evs, some (r, k.mem))
  | .outOfFuel evs _ => (evs, none)
  | .stuck evs => (evs, none)

/-- The run in place shows what the executable run shows. -/
example (po : POrc) (fuel : Nat) (k : Cfg St AM Unit Nat Unit) :
    seen (runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel k) =
      seen (runExec (workers 5) po fuel k) :=
  runExecIn_serves (fun _ _ => rfl) po fuel k seen fun h => by
    rcases h with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | _ <;> rfl

/-- The workers' run in place finishes, or stops at a diverging step, exactly when their executable
run does, with the same events. -/
example (po : POrc) (fuel : Nat) (k k' : Cfg St AM Unit Nat Unit) (out : Array (Ev Unit Unit))
    (r : Except (Tid × Fault AErr) Unit) :
    (runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel k = .done out (r, k') ↔
        ∃ k₁, runExec (workers 5) po fuel k = .done out (r, k₁) ∧
          k' = k₁.hollow (workers 5) ⟨#[]⟩) ∧
      (runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel k = .stuck out ↔
        runExec (workers 5) po fuel k = .stuck out) :=
  ⟨runExecIn_done_iff (fun _ _ => rfl) po fuel k, runExecIn_stuck_iff (fun _ _ => rfl) po fuel k⟩

/-- Filled, the ends of the workers' two runs are equal. -/
example (po : POrc) (fuel : Nat) (k : Cfg St AM Unit Nat Unit) :
    haltFill (workers 5) (runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel k) =
      haltFill (workers 5) (runExec (workers 5) po fuel k) :=
  runExecIn_fill (fun _ _ => rfl) po fuel k

/-- A thread's state as the pool gives it, its history, and its store count, which lies outside
the memory component, read the same off a hollow configuration. -/
example (k : Cfg St AM Unit Nat Unit) (th : Thr St AM Unit Nat Unit) (t : Tid) :
    (k.hollow (workers 5) ⟨#[]⟩).stateOf (workers 5) (th.hollow (workers 5) ⟨#[]⟩) =
        k.stateOf (workers 5) th ∧
      (k.hollow (workers 5) ⟨#[]⟩).hist t = k.hist t ∧
      ((k.hollow (workers 5) ⟨#[]⟩).get t).map (fun th => th.st.count) =
        (k.get t).map (fun th => th.st.count) :=
  ⟨Cfg.stateOf_hollow .., Cfg.hist_hollow ..,
    Cfg.get_map_st_hollow _ _ St.count (fun _ _ => rfl) k t⟩

/-- Filling a configuration is hollowing it with its shared memory as the placeholder, and a
configuration hollowed twice is hollowed with the second placeholder. -/
example (k : Cfg St AM Unit Nat Unit) (b b' : AM) :
    k.fill (workers 5) = k.hollow (workers 5) k.mem ∧
      (k.hollow (workers 5) b).hollow (workers 5) b' = k.hollow (workers 5) b' :=
  ⟨Cfg.fill_eq_hollow .., Cfg.hollow_hollow ..⟩

/-- A run in place resumed from its end out of fuel is the executable run resumed from its end,
hollowed. -/
example (po : POrc) (fuel fuel' n : Nat) (k k' : Cfg St AM Unit Nat Unit)
    (out : Array (Ev Unit Unit))
    (h : runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel k =
      .outOfFuel out (n, k')) :
    ∃ k₁, runExec (workers 5) po fuel k = .outOfFuel out (n, k₁) ∧
      runExecIn (workers 5) po ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel' k' =
        haltHollow (workers 5) ⟨#[]⟩ (runExec (workers 5) po fuel' k₁) := by
  obtain ⟨k₁, h₁, rfl⟩ := (runExecIn_outOfFuel_iff (fun _ _ => rfl) po fuel k).1 h
  exact ⟨k₁, h₁, by rw [runExecIn_hollow]; exact runExecIn_eq (fun _ _ => rfl) po fuel' k₁⟩

-- a run in place out of fuel, resumed, ends with the executable run's memory
#guard match runExecIn (workers 5) (POrc.ofSeed 3) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) 5
    (crew 5 3 4) with
  | .outOfFuel _ (_, k) =>
    match runExecIn (workers 5) (POrc.ofSeed 3) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) 100 k with
    | .done _ (.ok (), k') => decide (k'.mem = ⟨#[0, 1, 2, 3, 0]⟩)
    | _ => false
  | _ => false

/-- A finished run's threads' states: filled (`Cfg.fill`), or as its entries hold them. -/
def states (filled : Bool) : WHalt → List St
  | .done _ (_, k) => (if filled then k.fill (workers 5) else k).thr.map (·.st)
  | _ => []

/-- The run in place of three workers of four stores, and their executable run, at seed `N`. -/
def both (N : Nat) : WHalt × WHalt :=
  (runExecIn (workers 5) (POrc.ofSeed N) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) 100 (crew 5 3 4),
    runExec (workers 5) (POrc.ofSeed N) 100 (crew 5 3 4))

-- filled, the threads' states of both runs are the same; unfilled, the entries of the run in place
-- hold the placeholder, and some entry of the executable run holds a memory
#guard (List.range 8).all fun N =>
  let (a, b) := both N
  states true a == states true b && !(states true a).isEmpty
#guard (List.range 8).all fun N =>
  let (a, b) := both N
  (states false a).all (·.mem == ⟨#[]⟩) && (states false b).any (·.mem != ⟨#[]⟩) &&
    (states false a).map (·.count) == (states false b).map (·.count)

/-- A worker's step that also counts, in its thread's state, whether its store left the memory's
array where it was (`cellsAddr`, an address read in `unsafe` code). -/
unsafe def workProbe (n : Nat) (_ : Tid) : Nat → SemM AErr St Unit (Next St AM Nat Unit)
  | 0 => pure (.done ())
  | c + 1 => do
    let a ← cellsAddr
    access (.store (c % n) c)
    let b ← cellsAddr
    if a == b then modify fun s => { s with count := s.count + 1 }
    pure (.cont c)

/-- The probing workers' program. -/
unsafe def workersProbe (n : Nat) : Prog St AM AErr Unit Nat Unit Unit :=
  { L := L, step := workProbe n }

/-- How many of the stores of `t` workers of `w` stores each, beside a memory of `n` cells, left the
array where it was, of how many, at seed `N`: run in place (`inPlace`) or by `runExec`. -/
unsafe def stays (inPlace : Bool) (N n t w : Nat) : String :=
  let fuel := t * (w + 1) + 1
  let r := if inPlace then
      runExecIn (workersProbe n) (POrc.ofSeed N) ⟨#[]⟩ (fun _ => ()) (fun _ _ => []) fuel
        (crew n t w)
    else runExec (workersProbe n) (POrc.ofSeed N) fuel (crew n t w)
  match r with
  | .done _ (.ok (), k) => s!"{(k.thr.map (·.st.count)).sum} of {t * w}"
  | _ => "no end"

/-- info: "in place: 2000 of 2000, 2000 of 2000 at seed 7; runExec: 0 of 2000" -/
#guard_msgs in
#eval s!"in place: {stays true 0 64 4 500}, {stays true 7 64 4 500} at seed 7; \
  runExec: {stays false 7 64 4 500}"

end Array

end FVM.Tests.Concurrency.Pool.Run.InPlace
