import FVM.Tests.Concurrency.Pool.Toy
import FVM.Tests.Concurrency.Pool.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Basic`

The pool over the toy language and its memory with one state
(`FVM.Tests.Concurrency.Pool.Toy`): a writer of data then a flag beside a reader of the flag
then the data, under every schedule of a bounded length and under every interleaving (only the
outcomes some interleaving gives),
`spawn` and `join` (tree ids: the main thread's `k`-th child is `[k]`; the joined result, the
`spawn` and `join` events), a spawn that orders nothing (run as any spawn, its event of kind
`unsync`), the faults of a bad join, each with its join event, a detach (its event and mark; the
faults of a join of a detached thread, at once, whether that thread finishes or not, also when the
detach comes while the join waits, of a second detach, of a detach of a thread joined or not
created, each with its event; the child of a spawn that orders nothing detached as any), and a
thread blocked on a condition (`Wait.cond`): not ready while it is false, resumed when it holds,
and a deadlock when nothing makes it true. The ids of the threads two threads spawn do not depend on
which spawns first (`spawnIds`). The scheduler from a seed: seed `0` picks the first ready thread,
another seed answers with splitmix64's outputs (checked against the generator's outputs for seed
1234567), and a seeded run of the writer and the reader ends with one of their three outcomes.
Compiled code reads a recorded scheduler through an array (`POrc.ofList_eq_ofListArray`): checked
on the compiler's output, and by reading 100000 answers. `POrc.ofListOnce` answers as `POrc.ofList`
and builds each listed thread's oracle once: checked by address, and by reading 100000 answers of
one thread, each through `thr`.

The explorer reports the interleavings its bound on moves cuts (`Toy.Runs`), and every check over
every interleaving also checks that it cut none.
-/

namespace FVM.Tests.Concurrency.Pool.Basic

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- The writer: data `x` (cell 0), then flag `y` (cell 1). -/
def writer : List Ins := [.st 0 1, .st 1 1]

/-- The reader: flag into register 0, data into register 1; its result is `10 y + x`. -/
def reader : List Ins := [.ld 0 1, .ld 1 0]

/-- A thread's diverging stream is tagged by the trace base's event map. -/
example (i : Tid) (s : Str Nat) :
    tagStr (M := Unit) i s = s.map fun e => ((i, .ev e) : Ev Nat Unit) := rfl

/-! ## Data then flag, two threads, every schedule of length 8 -/

/-- The reader's results over every schedule of length 8 that lets the pool stop. -/
def mpSched : List Nat :=
  ((schedules 2 8).filterMap fun sch => runOut 8 sch (start [writer, reader])).filterMap
    fun rs => rs.getD 1 none

-- every schedule of length 8 runs both threads to the end (3 steps each, then the stop)
#guard ((schedules 2 8).map fun sch => (runOut 8 sch (start [writer, reader])).isSome).all id
-- the outcomes of the interleavings: neither, data only, both; never the flag without the data
-- (`10`)
#guard mpSched.all fun r => r ∈ [0, 1, 11]
#guard [0, 1, 11].all fun r => r ∈ mpSched
#guard !(mpSched.contains 10)

/-! ## Data then flag, every interleaving -/

/-- Every interleaving of the writer and the reader. -/
def mpRuns : Runs (List (Option Nat) × Option Tid) := explore 10 (start [writer, reader])

/-- The reader's results over every interleaving. -/
def mpAll : List Nat := mpRuns.ended.filterMap fun o => o.1.getD 1 none

-- every interleaving ends within the bound
#guard mpRuns.cut = 0
#guard mpAll.length = 20  -- `(3 + 3)! / (3! 3!)` interleavings of two three-step threads
#guard mpAll.all fun r => r ∈ [0, 1, 11]
#guard [0, 1, 11].all fun r => r ∈ mpAll

/-! ## `spawn` and `join` -/

/-- Main spawns the writer (id into register 2) and the reader (id into register 3), joins both
(the writer's result into register 0, the reader's into register 1) and finishes with
`10 · 0 + reader's result`. -/
def mainMP : List Ins := [.spawn 2 writer, .spawn 3 reader, .join 0 2, .join 1 3]

/-- Main's results over every interleaving. -/
def mainAll : Runs (List (Option Nat) × Option Tid) := explore 30 (start [mainMP])

-- every interleaving ends within the bound, with no fault and every thread finished; the children
-- are the main thread's first two: `[0]`, `[1]`
#guard mainAll.all fun o => o.2 = none ∧ o.1.length = 3 ∧ o.1.all Option.isSome
#guard mainAll.all fun o => o.1.getD 1 none = some 0
#guard (mainAll.ended.filterMap fun o => o.1.head?.join).all fun r => r ∈ [0, 1, 11]
#guard [0, 1, 11].all fun r => r ∈ (mainAll.ended.filterMap fun o => o.1.head?.join)

-- the spawn and join events, tagged with the parent, carry the child's id
#guard (runTrace 30 [] (start [mainMP])).filter (fun e => match e.2 with
    | .spawn _ _ | .join _ => true | _ => false) =
  [([], .spawn [0]), ([], .spawn [1]), ([], .join [0]), ([], .join [1])]
-- the threads' own events are tagged with their thread
#guard runTrace 30 [] (start [[.spawn 2 [.out 3], .join 0 2, .out 0]]) =
  [([], .spawn [0]), ([0], .ev 0), ([], .join [0]), ([], .ev 0)]
-- the toy's registers hold the codes of the ids: the main thread's first child is `1`
#guard Tid.enc [0] = 1 ∧ Tid.enc [1] = 2 ∧ Tid.enc [0, 0] = 3 ∧ Tid.dec 3 = [0, 0]

/-! ## A spawn that orders nothing

The pool runs a spawn of kind `unsync` as any spawn; only its event differs, for the models. -/

-- main spawns the writer with a spawn that orders nothing and joins it: the same outcomes as with
-- an ordinary spawn, in every interleaving
#guard let a := explore 30 (start [[.async 2 writer, .join 0 2]])
  let s := explore 30 (start [[.spawn 2 writer, .join 0 2]])
  a.cut = 0 ∧ s.cut = 0 ∧ a.ended.map (·.2) = s.ended.map (·.2)
-- the spawn's event carries its kind, the join's is as for any thread
#guard runTrace 30 [] (start [[.async 2 writer, .join 0 2]]) =
  [([], .spawn [0] .unsync), ([], .join [0])]
-- an ordinary spawn's event is of kind `sync`
#guard runTrace 30 [] (start [[.spawn 2 writer, .join 0 2]]) =
  [([], .spawn [0] .sync), ([], .join [0])]

/-! ## Ids do not depend on the interleaving

The main thread spawns `A` and `B`, each of which spawns a child that emits. Under creation-order
ids the two grandchildren would swap ids between the schedule that runs `A`'s spawn first and the
one that runs `B`'s first; tree ids name `A`'s child `[0, 0]` and `B`'s `[0, 1]` under both. -/

/-- `A` and `B`: each spawns a child that emits `7`. -/
def spawner : List Ins := [.spawn 2 [.st 3 7, .ld 0 3, .out 0]]

/-- The spawn events of a run of the main thread spawning `A` then `B`. -/
def spawnIds (sch : List Nat) : List (Ev Nat Unit) :=
  (runTrace 40 sch (start [[.spawn 2 spawner, .spawn 3 spawner]])).filter fun e => match e.2 with
    | .spawn _ _ => true | _ => false

-- `A`'s spawn first (the scheduler picks the first ready thread), then `B`'s
#guard spawnIds [0, 0, 1, 2] = [([], .spawn [0]), ([], .spawn [1]), ([0], .spawn [0, 0]),
  ([1], .spawn [0, 1])]
-- `B`'s spawn first: the same ids
#guard spawnIds [0, 0, 2, 1] = [([], .spawn [0]), ([], .spawn [1]), ([1], .spawn [0, 1]),
  ([0], .spawn [0, 0])]

/-! ## Faults -/

-- a second join of a thread is a fault of the joiner
#guard (explore 30 (start [[.spawn 2 writer, .join 0 2, .join 1 2]])).all fun o => o.2 = some []
-- joining itself (main's id has code 0, register 2 holds 0) is a fault
#guard explore 10 (start [[.join 0 2]]) = ⟨[([none], some [])], 0⟩
-- joining a thread not created (code 5, the id `[1, 0]`) is a fault
#guard explore 10 (start [[.st 2 5, .ld 2 2, .join 0 2]]) = ⟨[([none], some [])], 0⟩
-- every bad join emits its failed join's event, which says why, the last of the run
#guard runTrace 10 [] (start [[.join 0 2]]) = [([], .badJoin [] .self)]
#guard runTrace 30 [] (start [[.spawn 2 writer, .join 0 2, .join 1 2]]) =
  [([], .spawn [0]), ([], .join [0]), ([], .badJoin [0] .joined)]
#guard runTrace 10 [] (start [[.st 2 5, .ld 2 2, .join 0 2]]) = [([], .badJoin [1, 0] .absent)]

/-! ## Detaching a thread

A detach gives up the right to join a thread; its end is then nobody's to join. -/

-- main spawns the writer and detaches it: every interleaving ends with no fault and both threads
-- finished, the writer's result joined by nobody
#guard let os := explore 30 (start [[.spawn 2 writer, .detach 2]])
  os.ended ≠ [] ∧ os.all (·.2 = none)
-- the detach's event names the detached thread, after its spawn
#guard runTrace 30 [] (start [[.spawn 2 writer, .detach 2]]) = [([], .spawn [0]), ([], .detach [0])]
-- the detached thread's entry is marked, and not joined
#guard (match runN prog (orc []) 30 (0, start [[.spawn 2 writer, .detach 2]]) with
  | .ret _ (.inr (.ok (), k)) => (k.get [0]).map fun u => (u.detached, u.joined)
  | _ => none) = some (true, false)
-- a thread detaches itself, and its parent then joins it: a fault of the parent once the child
-- is detached, in every interleaving, whose event says why
#guard (explore 30 (start [[.spawn 2 [.detachSelf], .st 3 0, .join 0 2]])).all
  fun o => o.2 = some []
#guard runTrace 30 [] (start [[.spawn 2 [.detachSelf], .st 3 0, .join 0 2]]) =
  [([], .spawn [0]), ([0], .detach [0]), ([], .badJoin [0] .detached)]
-- a second detach is a fault
#guard runTrace 30 [] (start [[.spawn 2 writer, .detach 2, .detach 2]]) =
  [([], .spawn [0]), ([], .detach [0]), ([], .badJoin [0] .detached)]
-- a detach of a thread joined already is a fault
#guard runTrace 30 [] (start [[.spawn 2 writer, .join 0 2, .detach 2]]) =
  [([], .spawn [0]), ([], .join [0]), ([], .badJoin [0] .joined)]
-- a detach of a thread not created (code 5, the id `[1, 0]`) is a fault
#guard runTrace 10 [] (start [[.st 2 5, .ld 2 2, .detach 2]]) = [([], .badJoin [1, 0] .absent)]
-- the child of a spawn that orders nothing is detached as any thread, and a join of it then faults
#guard runTrace 30 [] (start [[.async 2 writer, .detach 2, .join 0 2]]) =
  [([], .spawn [0] .unsync), ([], .detach [0]), ([], .badJoin [0] .detached)]
-- a join of a detached thread is judged at once, whether that thread finishes or not: the child
-- waits for good on a cell nobody sets (the blocking wait of `progB`), and the main thread's join
-- of it faults all the same, in every interleaving, with the event that says why
#guard let os := explore 30 (start [[.spawn 2 [.wait 3], .detach 2, .join 0 2]]) progB
  os.ended ≠ [] ∧ os.all (· = ([none, none], some []))
#guard (match runN progB (orc []) 30 (0, start [[.spawn 2 [.wait 3], .detach 2, .join 0 2]]) with
  | .ret l _ => l
  | .div _ => []) = [([], .spawn [0]), ([], .detach [0]), ([], .badJoin [0] .detached)]
-- a join that waits faults once another thread detaches its target: thread `[1]` detaches thread
-- `[0]`, which waits for good, while the main thread joins it, both loading `[0]`'s code first
#guard (explore 30 (start [[.st 1 (Tid.root.child 0).enc, .ld 2 1, .join 0 2], [.wait 3],
    [.st 2 (Tid.root.child 0).enc, .ld 2 2, .detach 2]]) progB).all (·.2 = some [])

/-! ## Deadlock: the pool stops with a blocked thread -/

-- two threads joining each other: both blocked, no fault, the pool stops
#guard let os := explore 10 (start [[.st 2 1, .ld 2 2, .join 0 2], [.join 0 2]])
  os.ended ≠ [] ∧ os.all (· = ([none, none], none))

/-! ## Blocking on a condition -/

/-- Thread 0 sets the flag (cell 2) then writes its result; thread 1 waits for the flag with the
blocking `wait` (`progB`). -/
def flagged : Cfg TM TM Nat Ctl Nat := start [[.st 2 1], [.wait 2, .ld 0 2]]

/-- After thread 1's first step: blocked on the flag, which is still zero. -/
def blockedK : Option (Cfg TM TM Nat Ctl Nat) :=
  match move progB (orc []) flagged [0] with
  | some (.ret _ (.ok (), k)) => some k
  | _ => none

-- thread 1 blocks, and is not ready while the flag is zero: only thread 0 can move
#guard (blockedK.map fun k => (k.thr[1]?.map fun th => match th.status with
  | .blocked (.cond _ _) => true | _ => false)) = some (some true)
#guard (blockedK.map (·.readyList)) = some [[]]
-- once thread 0 has set the flag, thread 1 is ready again; its wake-up emits nothing
#guard (blockedK.bind fun k => match move progB (orc []) k [] with
  | some (.ret _ (.ok (), k')) => some k'.readyList | _ => none) = some [[], [0]]
#guard (blockedK.bind fun k => match move progB (orc []) k [] with
  | some (.ret _ (.ok (), k')) => (match move progB (orc []) k' [0] with
    | some (.ret l (.ok (), _)) => some l.length | _ => none)
  | _ => none) = some 0
-- every interleaving ends with both threads finished and thread 1 seeing the flag: `10 · 1`
#guard (explore 20 flagged progB).all fun o => o.2 = none ∧ o.1 = [some 0, some 10]
-- under the schedule that always picks the highest ready thread, the pool stops: no spinning
#guard runOut 20 (List.replicate 20 1) flagged progB = some [some 0, some 10]
-- the spinning `wait` under the same schedule never stops: thread 0 starves
#guard runOut 20 (List.replicate 20 1) flagged = none

-- a deadlock: thread 0 waits for a flag nobody sets; the pool stops with it blocked
#guard (explore 10 (start [[.wait 2]]) progB) = ⟨[([none], none)], 0⟩
#guard runOut 10 [] (start [[.wait 2]]) progB = some [none]

/-! ## The scheduler from a seed -/

-- splitmix64 seeded with 1234567 (state advanced by the golden gamma, then the finaliser):
-- `seedSched N n` is its `n`-th output, counting from `0`
#guard (List.range 5).map (seedSched 1234567) = [6457827717110365317, 3203168211198807973,
  9817491932198370423, 4593380528125082431, 16408922859458223821]
-- seed `0` answers `0` at every step, so it picks the first ready thread in creation order
#guard (List.range 20).all fun n => schedOf 0 n = 0
#guard (start [writer, reader]).pick (schedOf 0 5) = some Tid.root
-- another seed answers with splitmix64's outputs, and every thread reads the zero oracle
#guard (List.range 20).all fun n => schedOf 7 n = seedSched 7 n
#guard (List.range 4).all fun n => ((POrc.ofSeed 7).thr [n]).int n = 0
-- a seeded run of the writer and the reader stops, with one of their three outcomes
#guard (List.range 16).all fun N =>
  match runN prog (POrc.ofSeed N) 8 (0, start [writer, reader]) with
  | .ret _ (.inr (.ok (), k)) => (k.thr.map explore.results).getD 1 none ∈ [some 0, some 1, some 11]
  | _ => false

/-! ## A recorded scheduler in compiled code

Compiled code reads the scheduler's list of `POrc.ofList` through an array
(`POrc.ofList_eq_ofListArray`, `@[csimp]`): the compiled form of a definition that calls
`POrc.ofList` calls `POrc.ofListArray` (`#guard_msgs` on the compiler's output), and a `#guard`
sums 100000 answers read from a list of that length, which reading the list would do by walking
about 5·10⁹ entries. -/

/-- FVM.Concurrency.POrc.ofListArray -/
#guard_msgs (substring := true) in
set_option trace.compiler.ir.result true in
/-- The scheduler's answer at pool step `n`, from the recorded list `sched`. -/
def schedAt (sched : List Nat) (n : Nat) : Nat := (POrc.ofList (fun _ => ([], [])) sched).sched n

/-- The sum of the scheduler's answers at the first `n` pool steps, from the list `0, …, n - 1`. -/
def sumSched (n : Nat) : Nat :=
  let po := POrc.ofList (fun _ => ([], [])) (List.range n)
  (List.range n).foldl (fun s i => s + po.sched i) 0

#guard sumSched 100000 == 100000 * 99999 / 2
#guard (List.range 5).map (schedAt [3, 1, 4]) == [3, 1, 4, 0, 0]

/-! ## Each listed thread's oracle built once

`POrc.ofListOnce` is `POrc.ofList`, whatever the threads listed (`POrc.ofList_eq_ofListOnce`), and
answers as it does, listed thread or not. It builds a listed thread's oracle once: two reads of
`thr` at a listed thread give the same object, which `sameOrc`
(`FVM.Tests.Concurrency.Pool.Support`) checks by address in `unsafe` code that only `#eval` runs; at
a thread not listed, and through `POrc.ofList`, each read builds the oracle again. A fold that reads
100000 answers of one thread, each through `thr`, ends at once, where building the thread's oracle
at each read would turn its list into an array 100000 times. -/

/-- Thread `t`'s recorded answers: `0, …, |t| + 2` internal, `|t|` from the environment. -/
def thrs (t : Tid) : List Nat × List Nat := (List.range (t.length + 3), [t.length])

example (ids : List Tid) (sched : List Nat) :
    POrc.ofListOnce ids thrs sched = POrc.ofList thrs sched :=
  (POrc.ofList_eq_ofListOnce ids thrs sched).symm

#guard [[], [0], [1, 2], [7]].all fun t => (List.range 6).all fun n =>
  ((POrc.ofListOnce [[], [1, 2]] thrs [4]).thr t).int n == ((POrc.ofList thrs [4]).thr t).int n &&
  ((POrc.ofListOnce [[], [1, 2]] thrs [4]).thr t).env n == ((POrc.ofList thrs [4]).thr t).env n
#guard (List.range 3).map (POrc.ofListOnce [[]] thrs [4, 2]).sched == [4, 2, 0]

/-- info: "listed: true, not listed: false, POrc.ofList: false" -/
#guard_msgs in
#eval s!"listed: {sameOrc (POrc.ofListOnce [[], [0]] thrs []) [0]}, \
  not listed: {sameOrc (POrc.ofListOnce [[], [0]] thrs []) [1]}, \
  POrc.ofList: {sameOrc (POrc.ofList thrs []) [0]}"

/-- The sum of thread `[0]`'s first `n` internal answers, each read through `thr`, at the oracle
of the list `0, …, n - 1` built once. -/
def sumOnce (n : Nat) : Nat :=
  let po := POrc.ofListOnce [[], [0]] (fun _ => (List.range n, [])) []
  (List.range n).foldl (fun s i => s + (po.thr [0]).int i) 0

#guard sumOnce 100000 == 100000 * 99999 / 2

end FVM.Tests.Concurrency.Pool.Basic
