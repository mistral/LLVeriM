import FVM.Libraries.SyncObjects.Run
import FVM.Libraries.SyncObjects.Registry
import FVM.Libraries.Concurrency.Pool.Terminates

/-!
# The synchronisation objects on a toy instance, every interleaving explored

A toy instance of the library: shared memory is a `32`-bit word at each
natural address, a `64`-bit access covering two (the low half first), and the condition variables'
queues, keyed by address (`Mem`, `Q`); each access is one pool step (so the memory is sequentially
consistent), pointers are addresses, values are the word read with a success flag, and an object's
fields are at the next addresses (`Lay`). A thread runs a list of operations (`Op`): the library's
calls, plain loads and stores of a register, and a condition wait guarded by the register.

Every interleaving of a few threads is explored (`explore`), and the outcomes checked:
* **mutual exclusion**: two threads increment a counter under a mutex, a load and a store in two
  steps, and every interleaving ends with `2`; without the mutex one ends with `1`;
* **the UB of misuse**: relocking, unlocking a mutex not held, waiting without the mutex, a
  recursive initialisation, a destroyed mutex; destroying a mutex a condition wait uses, or a
  condition variable a thread waits on, UB on every interleaving; initialising either during a
  wait;
* `trylock` of a mutex held answers `EBUSY`;
* **a condition variable**: a waiter that checks a flag under the mutex and waits while it is `0`
  is always woken by a thread that sets it and signals, so every interleaving ends (two waiters and
  one signal: `FVM.Tests.SyncObjects.Signal`); `Cond.init`
  zeroes a leftover count of waiters, which without it makes the waiter fault, and withdraws the
  record: a record from before it, equal to the counter after it, no longer makes a destruction or
  a wait with another mutex UB, which are `unsupported` instead on runs that overlap a waiter's
  call, UB in POSIX anyway (a weakening; the withdrawal's gain is the registry's report of a copy,
  below), and a waiter that records its start between the initialisation's two steps may have it
  withdrawn, but has blocked in the queue by the time a thread that takes the mutex destroys the
  condition variable, UB by the queue; the counter moves
  by `2`, so it never reaches the destroyed word, and a signal that would wrap it is
  `unsupported`; a destruction, or a wait with another mutex, that finds a waiter in the condition
  variable's queue is UB (`Cond.blocked`, `Cond.clashCounter`), as after two waiters and one
  signal, the waiter it left in the queue; one that finds a waiter counted and none in the queue
  (a woken waiter is out of it) is UB while the counter equals the record, `unsupported`
  otherwise, a wait with another mutex UB also when the record equals the counter its wait began
  at, and UB when it finds the counter destroyed (runs from the middle
  of the wait, on given words: `startIn`); a destruction is never UB when the one waiter was
  blocked before the signal, which wakes it;
* **a guard**: two threads acquiring it, the one that claims it initialising and releasing it,
  initialise the object once in every interleaving.
* **the registry of initialised objects** (`Registry.note`), at integer addresses, outside the
  pool, every case of its verdict: a second initialisation of a live object, a use or destruction
  of one never initialised unless its words are all zero, a use or a second destruction of a
  destroyed one, and a use or destruction as another kind are UB; an initialisation over a live
  object of another kind is `unknown`; a condition variable's words, which `Cond.init` leaves not
  all zero (`ObjKind.words`); and a call's step noted in it (`noted`), on the toy's accesses with a
  note that reads a fixed registry: the registry's UB comes before the step's, and the step's
  before the registry's `unknown` and a refused all-zero object;
* **the protocols with a registry** kept in the toy's memory, each call noted at its first step: a
  waiter beside the initialisation of storage that held a condition variable ends done, or with a
  fault, in every interleaving, the initialisation's noted step being its store; a waiter and a
  signaller end as without the registry; an initialisation while a waiter is counted is UB at its
  note, before the waiter's own report; destroying a condition variable a thread waits on still
  faults; a wait counts itself before it reads the counter, so beside a destruction and an
  initialisation during a wait it ends done, or with a fault, in every interleaving, with or without
  the registry, and a destruction right after the count is outside the
  model on that interleaving unless the record shows the waiter, UB where the waiter reads the
  counter between the destruction's exchange of the counter and its last step or records its start
  before that last step (each run move by move, `ends`); an initialisation alone after the read
  loses no wake-up without a registry, the waiter, in the queue, woken by the next signal and
  reporting the initialisation when it leaves; and an
  initialisation between a destruction's two steps leaves the object destroyed.
* **a spurious wake-up**, the waiter's choice at its release (`spurOrc`): the waiter frees the
  mutex, never enters the condition variable's queue, retakes the mutex, and its wait returns `0`,
  in every interleaving beside a signal; beside a waiter blocked in the queue, a signal wakes that
  one, and a destruction is UB by the queue, the spurious waiter having withdrawn the other's
  record with its own.

An interleaving the bound on moves cuts is reported with its threads as they stood, not dropped,
and every check over every interleaving reads that each one's threads all finished, or that a fault
ended it, which a cut interleaving fails: a check that passes has seen every interleaving to its
end.
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Toy

open FVM FVM.Memory FVM.Concurrency

/-- The toy's errors. -/
inductive Err where
  | ub (why : String)
  | unsupported (what : String)
  | abort (why : String)
  deriving DecidableEq, Repr

instance : SyncErr Err where
  ub := .ub
  unsupported := .unsupported
  abort := .abort

/-- Shared memory: a `32`-bit word at each natural address, and the condition variables' queues,
keyed by address. -/
structure Mem where
  words : Nat → Nat
  qs : QueueState Nat := QueueState.empty

/-- The `w`-bit word at `q`: the word there, or for `64` bits the words at `q` and `q + 1`, the low
half first. -/
def word (w : Nat) (m : Mem) (q : Nat) : Nat :=
  if w = 64 then m.words q + 2 ^ 32 * m.words (q + 1) else m.words q

/-- A thread's state: the shared memory and the thread's oracle counters. -/
structure St where
  mem : Mem
  ticks : Ticks := {}

instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- The shared memory in a thread's state. -/
def L : Lens St Mem :=
  ⟨St.mem, fun m s => { s with mem := m }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev M := SemM Err St Nat

def rd (q : Nat) : M Nat := do return (← get).mem.words q

def wr (q x : Nat) : M Unit :=
  modify fun s =>
    { s with mem := { s.mem with words := fun a => if a = q then x else s.mem.words a } }

/-- Read the `w`-bit word at `q` (`word`). -/
def rdW (w q : Nat) : M Nat := do return word w (← get).mem q

/-- Write the `w`-bit word `x` at `q`, split as `word` reads it. -/
def wrW (w q x : Nat) : M Unit :=
  if w = 64 then do
    wr q (x % 2 ^ 32)
    wr (q + 1) (x / 2 ^ 32)
  else wr q x

/-- **The toy's accesses**: each is one step of the pool on the `w`-bit word at its pointer
(`word`); the value read and, for a compare-exchange, whether it wrote. A thread's owner code is
its id's code (`Tid.enc`): the main thread's owner word is `1`. No registry, every mutex of POSIX's
default type (the defaults). -/
def A : SyncOps Err St Nat Mem Nat (Nat × Bool) where
  acc a := match a with
    | .cas w q x y _ _ => do
      let v ← rdW w q
      if v = x.toNat then
        wrW w q y.toNat
        return (v, true)
      else return (v, false)
    | .rmw op w q x _ => do
      let v ← rdW w q
      let n : BitVec w := match op with
        | .xchg => x
        | .add => BitVec.ofNat w v + x
        | .sub => BitVec.ofNat w v - x
      wrW w q n.toNat
      return (v, true)
    | .load w q _ => do return (← rdW w q, true)
    | .store w q x _ => do
      wrW w q x.toNat
      return (0, true)
  int w v := pure (BitVec.ofNat w v.1)
  casRes w v := pure (BitVec.ofNat w v.1, v.2)
  wordAt w m q := some (word w m q)
  tag q := pure (BitVec.ofNat 64 q)
  owner t := t.enc

/-- **The toy's queue operations** for its condition variables: keys are addresses, and the queues
lie in the shared memory, read and replaced with no access. A condition variable's queue makes no
ghost update (`Cond.queueRules`), and a condition wait enters it without the wait queue's wait, so
the protocol never runs `ghost` or `load`, and those two are placeholders. -/
def Q : QueueOps Err St Nat Mem Nat Nat where
  key := id
  get := do return (← get).mem.qs
  set qs := modify fun s => { s with mem := { s.mem with qs } }
  stateAt m := m.qs
  ghost _ := pure ()
  load := QueueOps.loadOf A.toAtomics

/-- The fields beside an object's first word: at the next address, but a condition variable's name
after its count, and its record of the latest waiter (`Layout.marked`) at the fifth address after
its counter, past the name and the tests' flag; `EBUSY` `16`. A condition variable's count, at the
address after its counter, is the high half of the `64`-bit word at the counter, as
`Layout.waiters` requires: an initialisation's `64`-bit store (`Cond.init`) zeroes it; so is
a mutex's count of users beside its lock word (`Layout.users`, `Mutex.init`). A mutex's owner field
and count of holders, which only a mutex that checks no owner uses, are at the tenth and eleventh
addresses after its lock word, past the words the tests show, the count the high half of the
`64`-bit word at the owner field, as `Layout.holders` requires. -/
def Lay : Layout Nat where
  claim := (· + 1)
  waiters := (· + 1)
  bound := (· + 2)
  users := (· + 1)
  owner := (· + 10)
  holders := (· + 11)
  ebusy := 16
  marked := (· + 5)

/-- A thread's operations. -/
inductive Op where
  /-- `pthread_mutex_lock` -/
  | lock (q : Nat)
  /-- `pthread_mutex_unlock` -/
  | unlock (q : Nat)
  /-- `pthread_mutex_trylock`, its status in the register -/
  | trylock (q : Nat)
  /-- `pthread_mutex_destroy` -/
  | destroy (q : Nat)
  /-- `pthread_mutex_init`, its status in the register -/
  | mutexInit (q : Nat)
  /-- a plain load into the register -/
  | load (x : Nat)
  /-- a plain store of the register plus `d` -/
  | store (x d : Nat)
  /-- `pthread_cond_wait` on `c` with the mutex `q` while the register is `0`, then a load of
  `x` into it -/
  | waitWhile (c q x : Nat)
  /-- `pthread_cond_wait` on `c` with the mutex `q`, once, its status in the register -/
  | wait (c q : Nat)
  /-- `pthread_cond_signal` -/
  | signal (c : Nat)
  /-- `pthread_cond_broadcast` -/
  | broadcast (c : Nat)
  /-- `pthread_cond_init`, its status in the register -/
  | condInit (c : Nat)
  /-- `pthread_cond_destroy`, its status in the register -/
  | condDestroy (c : Nat)
  /-- `__cxa_guard_acquire`, its answer in the register -/
  | guardAcquire (g : Nat)
  /-- `__cxa_guard_release` when the register is `1` -/
  | guardReleaseIf (g : Nat)

/-- A thread's control: its operations left, its register, a call between two of its steps. -/
structure Ctl where
  ops : List Op
  r : Nat := 0
  pend : Option (SyncStep Nat) := none

/-- One step of thread `i` on the accesses `B`: the pending call's next step, or the next
operation. -/
def stepWith (B : SyncOps Err St Nat Mem Nat (Nat × Bool)) (i : Tid) (c : Ctl) :
    M (Next St Mem Ctl Nat) :=
  let ret (c' : Ctl) (v : BitVec 32) : M (Next St Mem Ctl Nat) :=
    pure (.cont { c' with pend := none, r := v.toNat })
  match c.pend with
  | some s => SyncStep.run B Q Lay i (fun s => { c with pend := some s }) (ret c) s
  | none =>
    match c.ops with
    | [] => pure (.done c.r)
    | op :: ops =>
      let c' := { c with ops }
      match op with
      | .lock q =>
        Mutex.lockByKind B i q (ret c') { c' with pend := some (.lock q) }
          { c' with pend := some (.ownerCheck q .lock) }
      | .unlock q => Mutex.unlockStatus B Lay i q (fun s => { c' with pend := some s }) (ret c')
      | .trylock q => Mutex.trylock B Lay i q (fun s => { c' with pend := some s }) (ret c')
      | .destroy q =>
        Mutex.destroy B Lay "pthread_mutex_destroy" q (fun s => { c' with pend := some s }) (ret c')
      | .mutexInit q => Mutex.init B q (fun s => { c' with pend := some s }) (ret c')
      | .load x => do return .cont { c' with r := ← rd x }
      | .store x d => do
        wr x (c.r + d)
        pure (.cont c')
      | .waitWhile cv q x =>
        if c.r = 0 then
          let c'' := { c with ops := .load x :: op :: ops }
          Cond.waitStatus B Lay i cv q (fun s => { c'' with pend := some s }) (ret c'')
        else pure (.cont c')
      | .wait cv q =>
        Cond.waitStatus B Lay i cv q (fun s => { c' with pend := some s }) (ret c')
      | .signal cv => Cond.signal B Q "pthread_cond_signal" cv (some 1) (ret c')
      | .broadcast cv => Cond.signal B Q "pthread_cond_broadcast" cv none (ret c')
      | .condInit cv => Cond.init B cv fun s => { c' with pend := some s }
      | .condDestroy cv =>
        Cond.destroy B Lay "pthread_cond_destroy" cv fun s => { c' with pend := some s }
      | .guardAcquire g => Guard.check B g (fun s => { c' with pend := some s }) (ret c')
      | .guardReleaseIf g =>
        if c.r = 1 then Guard.release B g (pure (.cont c')) else pure (.cont c')

/-- One step of thread `i` on the toy's accesses. -/
def step (i : Tid) (c : Ctl) : M (Next St Mem Ctl Nat) := stepWith A i c

/-- The toy program for the pool. -/
def prog : Prog St Mem Err Nat Ctl Nat Unit := { L, step }

/-- The id of the `j`-th thread of a start: the main thread, then its first children. -/
def startId (j : Nat) : Tid := if j = 0 then .root else Tid.root.child (j - 1)

/-- Threads started at the given controls, a call in progress among them if need be, on the
words `m` and no waiter in a queue. -/
def startIn (m : Nat → Nat) (cs : List Ctl) : Cfg St Mem Nat Ctl Nat :=
  { mem := { words := m }, thr := cs.mapIdx fun j c =>
      { id := startId j, st := { mem := { words := m } }, status := .run c,
        kids := if j = 0 then cs.length - 1 else 0 } }

/-- Threads started at the given operations, on a memory of zeros. -/
def start (codes : List (List Op)) : Cfg St Mem Nat Ctl Nat :=
  startIn (fun _ => 0) (codes.map fun ops => { ops })

/-- The memory with the given words at their addresses, and `0` elsewhere. -/
def memOf (ws : List (Nat × Nat)) : Nat → Nat := fun a => (ws.lookup a).getD 0

/-- The zero oracle (no spurious wake-up), any schedule: `explore` picks the thread itself. -/
def orc : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- **Every outcome of every interleaving** of the program `p` (the toy's, by default), at the
oracle `o` (`orc`, no spurious wake-up, by default), within `fuel` moves: the threads' results
(`none` for a thread not finished: blocked for good, faulted, or out of fuel), the fault if any,
and the words at addresses `0`–`9`. An interleaving out of fuel ends with its threads as they are,
so a check that every thread finished fails on it. -/
def explore (fuel : Nat) (k : Cfg St Mem Nat Ctl Nat)
    (p : Prog St Mem Err Nat Ctl Nat Unit := prog) (o : POrc := orc) :
    List (List (Option Nat) × Option (Fault Err) × List Nat) :=
  match fuel with
  | 0 => [(k.thr.map res, none, (List.range 10).map k.mem.words)]
  | n + 1 =>
    match k.readyList with
    | [] => [(k.thr.map res, none, (List.range 10).map k.mem.words)]
    | rs => rs.flatMap fun i =>
      match move p o k i with
      | some (.ret _ (.ok (), k')) => explore n k' p o
      | some (.ret _ (.error f, k')) =>
        [(k'.thr.map res, some f, (List.range 10).map k'.mem.words)]
      | _ => [(k.thr.map res, none, (List.range 10).map k.mem.words)]
where
  res (th : Thr St Mem Nat Ctl Nat) : Option Nat :=
    match th.status with
    | .done r => some r
    | _ => none

/-! ## Mutual exclusion

The mutex at `0`, the counter at `5`; each thread loads the counter and stores it plus one in two
steps. -/

def incr : List Op := [.lock 0, .load 5, .store 5 1, .unlock 0]

-- With the mutex, every interleaving ends with both threads done and the counter at `2`.
#guard (explore 40 (start [incr, incr])).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[5]? == some 2

-- Without it, an interleaving loses an increment.
#guard (explore 40 (start [[.load 5, .store 5 1], [.load 5, .store 5 1]])).any fun (rs, _, ws) =>
  rs.all Option.isSome && ws[5]? == some 1

-- The mutex's word is free again at the end.
#guard (explore 40 (start [incr, incr])).all fun (rs, _, ws) =>
  rs.all Option.isSome && ws[0]? == some 0

/-! ## The UB of misuse -/

-- A relock.
#guard explore 10 (start [[.lock 0, .lock 0]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_lock: the calling thread holds the mutex already"))

-- An unlock of a free mutex.
#guard explore 10 (start [[.unlock 0]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: the calling thread does not hold the mutex"))

-- An unlock by a thread that does not hold the mutex: UB in every interleaving, whether another
-- thread holds it or it is free.
#guard (explore 20 (start [[.lock 0], [.unlock 0]])).all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: the calling thread does not hold the mutex"))

-- A destroyed mutex, then locked; a locked mutex destroyed.
#guard explore 10 (start [[.destroy 0, .lock 0]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_lock: a destroyed mutex"))
#guard explore 10 (start [[.lock 0, .destroy 0]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_destroy: a locked mutex"))

-- A wait without the mutex: the release's owner check.
#guard explore 10 (start [[.waitWhile 3 0 7]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: the calling thread does not hold the mutex"))

-- A recursive initialisation.
#guard explore 10 (start [[.guardAcquire 7, .guardAcquire 7]]) |>.all fun (_, f, _) =>
  f == some (.err (.ub
    "__cxa_guard_acquire: a recursive initialisation (the calling thread initialises it already)"))

/-! ## `trylock` -/

-- Held by the thread itself: `EBUSY`; free: `0`.
#guard explore 10 (start [[.lock 0, .trylock 0]]) == [([some 16], none,
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 10 (start [[.trylock 0]]) == [([some 0], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

/-! ## A condition variable

The mutex at `1`, the condition at `3` (its count of waiters at `4`, its mutex's name at `5` and
`6`, its record of the latest waiter at `8`), the flag at `7`. The waiter loads the flag under the
mutex and waits while it is `0`, reloading it after each wake-up; the signaller sets it (its
register is `0` after the lock) and signals under the mutex. -/

def waiter : List Op := [.lock 1, .load 7, .waitWhile 3 1 7, .unlock 1]

def signaller : List Op := [.lock 1, .store 7 1, .signal 3, .unlock 1]

-- Every interleaving ends, both threads done, the flag set, the mutex free, no waiter left.
#guard (explore 70 (start [waiter, signaller])).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[7]? == some 1 && ws[1]? == some 0 && ws[4]? == some 0

-- Some interleaving waits (the condition records the mutex's name, `1`), some does not.
#guard (explore 70 (start [waiter, signaller])).any fun (_, _, ws) => ws[5]? == some 1
#guard (explore 70 (start [waiter, signaller])).any fun (_, _, ws) => ws[5]? == some 0

-- A leftover count of `5`: the waiter finds other waiters, reads a name never written, and faults
-- (UB: the counter, `0`, equals the record, `0` in memory that no call has written, as a static
-- initialiser leaves it, which no signal has moved from, so the waiters counted are taken as
-- blocked, or about to block).
#guard explore 30 (start [[.store 4 5] ++ waiter]) |>.all fun (_, f, _) =>
  f == some (.err (.ub
    "pthread_cond_wait: another thread waits on the condition variable with another mutex"))
-- The same after a signal (the counter is `2`, the record `0`): a waiter counted may be one the
-- signal unblocked and that has not returned, past which POSIX ends the binding: `unsupported`.
#guard explore 30 (start [[.store 4 5, .signal 3] ++ waiter]) |>.all fun (_, f, _) =>
  f matches some (.err (.unsupported _))
-- The same leftover count written after `Cond.init`, which withdrew the record: no waiter has
-- recorded its start since, so none counted is taken as blocked: `unsupported` (with the record
-- kept, `0` equal to the counter, UB).
#guard explore 30 (start [[.condInit 3, .store 4 5] ++ waiter]) |>.all fun (_, f, _) =>
  f matches some (.err (.unsupported _))

-- `Cond.init` over a leftover count, counter and record: its `64`-bit store zeroes the count and
-- the counter, and it withdraws the record (`1`), so the waiter is the first and binds the
-- condition, and every interleaving ends as above.
def initWaiter : List Op := [.store 4 5, .store 3 9, .condInit 3] ++ waiter

#guard explore 10 (start [[.store 4 5, .store 3 9, .store 8 6, .condInit 3]]) == [([some 0], none,
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
#guard (explore 80 (start [initWaiter, signaller])).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[7]? == some 1 && ws[1]? == some 0 && ws[4]? == some 0

-- A record from before `Cond.init` (`2`), equal to the counter after a signal, and a waiter counted
-- that has not recorded its start (the count `1`, stored): the initialisation withdrew the record,
-- so neither a destruction nor a wait with another mutex (at `10`, the name `1` stored) takes the
-- waiter as blocked: both are `unsupported`. With the record kept, both were UB, which a real
-- waiter there would also make them (the call overlaps the waiter's): the withdrawal weakens these
-- verdicts (below, with a real waiter).
def staleRecord : List Op := [.store 8 2, .condInit 3, .signal 3, .store 4 1]

#guard explore 20 (start [staleRecord ++ [.condDestroy 3]]) |>.all fun (_, f, _) =>
  f == some (.err (.unsupported
    "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
#guard explore 20 (start [staleRecord ++ [.store 5 1, .lock 10, .wait 3 10]]) |>.all
  fun (_, f, _) => f == some (.err (.unsupported "pthread_cond_wait: another thread counted as \
    waiting on the condition variable with another mutex, which may have been unblocked"))

/-! ## A wait with another mutex

A wait on the condition at `3` with the mutex at `10` finds the condition bound to the mutex at
`1`: it reads the latest waiter's record (`Cond.clash`), then the counter and the condition
variable's queue (`Cond.clashCounter`), and is UB when a waiter is in the queue, or the record
equals the counter its wait began at or the counter it reads, `unsupported` otherwise. The runs
here start from the middle of the wait with no thread in the queue, so the record decides; a waiter
in the queue: `twoWaitersClash`, below. -/

/-- Whether a fault is the UB of a wait with another mutex. -/
def clashUB (f : Option (Fault Err)) : Bool :=
  f == some (.err (.ub
    "pthread_cond_wait: another thread waits on the condition variable with another mutex"))

/-- Whether a fault is the `unsupported` of a wait with another mutex. -/
def clashOut (f : Option (Fault Err)) : Bool :=
  f == some (.err (.unsupported "pthread_cond_wait: another thread counted as waiting on the \
    condition variable with another mutex, which may have been unblocked"))

/-- Every run of a wait with another mutex from its record's read, its wait begun at counter `v`,
beside threads at the operations `others`, on a condition variable whose counter is `n`, with two
waiters counted (the latest and this one), the name of the mutex at `1`, and the record `r`. -/
def clashRuns (n r v : Nat) (others : List (List Op) := []) :
    List (List (Option Nat) × Option (Fault Err) × List Nat) :=
  explore 20 (startIn (memOf [(3, n), (4, 2), (5, 1), (8, r)])
    ({ ops := [], pend := some (.condClash 3 (BitVec.ofNat 32 v)) } ::
      others.map fun ops => { ops }))

-- The latest waiter began at `0`, this wait too, and a signal has since made the counter `2`,
-- which woke it: no signal came between the two waits' starts, so the latest waiter was blocked,
-- or about to block, when this wait began: UB, though it is woken now.
#guard clashRuns 2 0 0 |>.all fun (_, f, _) => clashUB f
-- The same, this wait begun after the signal, at `2`: the latest waiter may have been woken before
-- this wait began, and is now: outside the model.
#guard clashRuns 2 0 2 |>.all fun (_, f, _) => clashOut f
-- The latest waiter began at `2`, after a signal that followed this wait's start at `0`, and the
-- counter is still `2`: it is blocked, or about to block, now: UB.
#guard clashRuns 2 2 0 |>.all fun (_, f, _) => clashUB f
-- The latest waiter and this wait began at `0`, and a signal comes in any interleaving: UB on
-- every one, from the record equal to the counter this wait began at.
#guard clashRuns 0 0 0 [[.signal 3]] |>.all fun (_, f, _) => clashUB f
-- The latest waiter began at `2`, after a signal that followed this wait's start at `0`, and a
-- further signal comes in any interleaving: UB only where it comes after the wait's read of the
-- counter, outside the model where it comes before.
#guard clashRuns 2 2 0 [[.signal 3]] |>.all fun (_, f, ws) =>
  (clashUB f && ws[3]? == some 2) || clashOut f
#guard clashRuns 2 2 0 [[.signal 3]] |>.any fun (_, f, _) => clashUB f
#guard clashRuns 2 2 0 [[.signal 3]] |>.any fun (_, f, _) => clashOut f
-- A destruction in any interleaving: where it marks the counter before the wait reads it, the wait
-- is UB, as a wait that finds a destroyed condition variable at its first steps: it has not
-- released its mutex, so the destruction ran during it; elsewhere one of the two reports UB first.
-- Every interleaving is UB.
#guard clashRuns 0 0 0 [[.condDestroy 3]] |>.all fun (_, f, _) => f matches some (.err (.ub _))
#guard clashRuns 0 0 0 [[.condDestroy 3]] |>.any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_wait: a destroyed condition variable"))
-- After a signal that woke the latest waiter, this wait begun after it (counter `2`, record `0`,
-- this wait's start `2`): the destruction and the wait's comparison are outside the model, but a
-- destroyed counter is UB for the wait, which had not released its mutex.
#guard clashRuns 2 0 2 [[.condDestroy 3]] |>.all fun (_, f, _) => f.isSome
#guard clashRuns 2 0 2 [[.condDestroy 3]] |>.any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_wait: a destroyed condition variable"))

/-! ## Destroying or initialising an object a condition wait uses

One wait, with no predicate and no signal (`.wait`): the waiter `held` takes the mutex at `1` and
waits on the condition at `3`; it blocks for good unless something wakes it. POSIX makes it
undefined to destroy the mutex while the wait uses it, or the condition variable while the thread
is blocked on it, and to initialise either while it is in use. -/

def held : List Op := [.lock 1, .wait 3 1, .unlock 1]

-- Destroying the mutex the wait uses: once the waiter has released it inside the wait, another
-- thread can take it and destroy it, and the count of users makes that UB. Every interleaving
-- faults: the destruction meets the lock held, the users, or the waiter meets a destroyed mutex.
#guard (explore 50 (start [held, [.lock 1, .unlock 1, .destroy 1]])).all fun (_, f, _) =>
  f.isSome
#guard (explore 50 (start [held, [.lock 1, .unlock 1, .destroy 1]])).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_destroy: a mutex that a condition wait uses"))

-- Destroying the condition variable the waiter is blocked on: some interleaving is UB at the
-- destruction (the waiter in the queue, or counted with the counter equal to the record, the
-- waiter's or the toy's initial `0`); every interleaving faults, the waiter meeting a destroyed
-- condition variable where it begins after the destruction.
#guard (explore 50 (start [held, [.lock 1, .unlock 1, .condDestroy 3]])).all fun (_, f, _) =>
  f.isSome
#guard (explore 50 (start [held, [.lock 1, .unlock 1, .condDestroy 3]])).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
-- A destruction beside the waiter, with no lock and no signal: a waiter that has read the counter
-- does not read it again, but enters the queue at its release, where no signal wakes it, so it
-- never returns before the destruction's verdict, and each of the 61 interleavings is UB.
#guard let r := explore 50 (start [held, [.condDestroy 3]])
  r.length == 61 && r.all fun (_, f, _) => f matches some (.err (.ub _))
-- With a signal: where it reached the waiter after it blocked, the waiter, woken, is out of the
-- queue but counted, and may be unblocked and not yet returned, which POSIX lets the destruction
-- pass: `unsupported`; where the waiter began after the signal and recorded the counter, it is
-- blocked: UB.
#guard (explore 50 (start [held, [.lock 1, .signal 3, .unlock 1, .condDestroy 3]])).any
  fun (_, f, _) => f == some (.err (.unsupported
    "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
#guard (explore 50 (start [held, [.lock 1, .signal 3, .unlock 1, .condDestroy 3]])).any
  fun (_, f, _) =>
    f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))

/-- POSIX's own example: the condition variable is destroyed right after a signal that every
waiter waited for. The waiter sets the flag at `7` and signals the second condition variable (at
`10`) under the mutex, then waits on the first (at `3`); the destroyer waits on the second until
the flag is set, which it can read only once the waiter released the mutex inside its wait, then
signals the first and destroys it. -/
def waitedFor : List Op := [.lock 1, .store 7 1, .signal 10, .wait 3 1, .unlock 1]

def destroyAfter : List Op :=
  [.lock 1, .load 7, .waitWhile 10 1 7, .signal 3, .unlock 1, .condDestroy 3]

-- No interleaving is UB: the signal finds the waiter in the queue, which it entered when it
-- released the mutex, and wakes it, so the destruction finds it counted but out of the queue; the
-- woken waiter's return finding the destroyed count, and the destruction finding it counted, are
-- `unsupported`, or the run is defined.
#guard (explore 80 (start [waitedFor, destroyAfter])).all fun (rs, f, _) =>
  (f.isSome || rs.all Option.isSome) && !(f matches some (.err (.ub _)))
#guard (explore 80 (start [waitedFor, destroyAfter])).any fun (_, f, _) =>
  f matches some (.err (.unsupported _))

-- Destroyed and then initialised again, both are usable: the mutex and the condition variable.
#guard explore 20 (start [[.destroy 1, .mutexInit 1, .lock 1, .unlock 1]]) |>.all fun (rs, f, _) =>
  rs.all Option.isSome && f.isNone
#guard explore 20 (start [[.condDestroy 3, .condInit 3, .signal 3]]) |>.all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[3]? == some 2 && ws[4]? == some 0

-- Initialising the mutex during the wait: the waiter, once signalled, retakes it and finds the
-- count of users zeroed.
#guard (explore 70 (start [held, [.lock 1, .unlock 1, .mutexInit 1, .signal 3]])).any
  fun (_, f, _) =>
    f == some (.err (.ub "pthread_cond_wait: the mutex was initialised during the wait"))

-- Initialising the condition variable during the wait: the waiter, once signalled, finds the
-- count of waiters zeroed.
#guard (explore 70 (start [held, [.lock 1, .unlock 1, .condInit 3, .signal 3]])).any
  fun (_, f, _) =>
    f == some (.err (.ub
      "pthread_cond_wait: the condition variable was initialised during the wait"))

-- A wait that begins during an initialisation, between its store and its withdrawal of the record
-- (a misuse), may record its start before the withdrawal, which then withdraws it; but the waiter
-- holds the mutex until it blocks in the queue, so the destruction, after the other thread's lock
-- of it, finds the waiter in the queue: UB. A waiter that takes the mutex after the other thread
-- released it meets the record already withdrawn: counted and not yet recorded at the destruction's
-- verdict, it is not shown blocked, `unsupported`; recorded (`0`, the counter), UB. Every
-- interleaving faults, but those where the initialisation's store zeroes the count after the
-- waiter counted itself: the destruction then finds no waiter and passes, and the waiter stays
-- blocked in the queue for good on the destroyed condition variable, the two misuses unreported
-- there (56 of the 251 interleavings).
def initDestroy : List Op := [.condInit 3, .lock 1, .unlock 1, .condDestroy 3]

#guard (explore 60 (start [held, initDestroy])).all fun (rs, f, ws) =>
  f.isSome || (rs == [none, some 0] && ws[3]? == some destroyedWord.toNat)
#guard let r := explore 60 (start [held, initDestroy])
  r.length == 251 && (r.filter fun (_, f, _) => f.isNone).length == 56
#guard (explore 60 (start [held, initDestroy])).any fun (_, f, _) =>
  f == some (.err (.unsupported
    "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
#guard (explore 60 (start [held, initDestroy])).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))

/-- A condition variable destroyed after an earlier waiter that began at `2` returned (its record
`2`, the name of the mutex at `1`): one thread initialises it again, signals (the counter `2`) and
destroys it, beside a real waiter. -/
def staleStart : Cfg St Mem Nat Ctl Nat :=
  startIn (memOf [(3, destroyedWord.toNat), (4, destroyedWord.toNat), (5, 1), (8, 2)])
    [{ ops := [.condInit 3, .signal 3, .condDestroy 3] }, { ops := held }]

-- The destruction meets the waiter counted but not yet recorded: the record, withdrawn by the
-- initialisation (still `1` at the end), does not show it blocked, `unsupported`, where the record
-- from before (`2`, equal to the counter) made it UB; the interleavings where the waiter records
-- its start after the signal (`2`, the counter), or blocks in the queue after the signal, which
-- then did not find it, are UB. The destruction overlaps the waiter's call, UB in POSIX either way:
-- the withdrawal weakens this verdict.
#guard (explore 60 staleStart).any fun (_, f, ws) =>
  ws[8]? == some 1 && f == some (.err (.unsupported
    "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
#guard (explore 60 staleStart).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))

-- The counter moves by `2` from an even value, so it never reaches the destroyed word; a signal
-- that would wrap it (from `2 ^ 32 - 2`) is `unsupported`: after the `2 ^ 31` signals that bring
-- the counter back to a waiter's record, which may have woken that waiter, a verdict would take it
-- for blocked.
#guard explore 10 (start [[.store 3 (2 ^ 32 - 4), .signal 3]]) |>.all
  fun (rs, f, ws) => rs.all Option.isSome && f.isNone && ws[3]? == some (2 ^ 32 - 2)
#guard explore 10 (start [[.store 3 (2 ^ 32 - 2), .signal 3]]) |>.all fun (_, f, _) =>
  f == some (.err (.unsupported "pthread_cond_signal: the condition variable's counter wraps"))

/-! ## A guard

The guard at `7` (its claim at `8`): each thread acquires it and, when the answer is `1`,
releases it. -/

def initOnce : List Op := [.guardAcquire 7, .guardReleaseIf 7]

-- Both threads end, the guard done and claimed once.
#guard (explore 40 (start [initOnce, initOnce])).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[7]? == some 1

-- Exactly one thread answers `1`.
#guard (explore 40 (start [initOnce, initOnce])).all fun (rs, _, _) =>
  rs.all Option.isSome && (rs.filter (· == some 1)).length == 1

/-! ## The registry of initialised objects (`FVM/Libraries/SyncObjects/Registry.lean`), at integer
addresses -/

/-- What the registry `os` saw of note `n` on the object of kind `k` at `key` (`zero`: its words
are all zero), or `none` for UB; the registry after it. -/
def noteR (os : List (Obj Nat)) (n : Note) (k : ObjKind) (key : Nat) (zero : Bool := false) :
    Option Seen × List (Obj Nat) :=
  match Registry.note os "f" n k key zero with
  | .ok (seen, os') => (some seen, os')
  | .error _ => (none, os)

-- An initialisation registers; a second one of the live object is UB; a use goes on.
#guard (noteR [] .init .mutex 1).1 == some .known
#guard (noteR (noteR [] .init .mutex 1).2 .init .mutex 1).1 == none
#guard (noteR (noteR [] .init .mutex 1).2 .use .mutex 1).1 == some .known
-- An object never initialised: UB unless its words are all zero, then `zero`, and registered (a
-- later initialisation is UB).
#guard (noteR [] .use .mutex 1).1 == none
#guard (noteR [] .use .mutex 1 true).1 == some .zero
#guard (noteR (noteR [] .use .mutex 1 true).2 .init .mutex 1).1 == none
-- A destroyed object: a use is UB, a second destruction too, an initialisation goes on.
#guard let os := (noteR (noteR [] .init .cond 2).2 .destroy .cond 2).2
  (noteR os .use .cond 2).1 == none && (noteR os .destroy .cond 2).1 == none &&
    (noteR os .init .cond 2).1 == some .known
-- Another kind: a use is UB, a destruction too; an initialisation over it is `unknown`.
#guard (noteR (noteR [] .init .cond 3).2 .use .mutex 3).1 == none
#guard (noteR (noteR [] .init .cond 3).2 .destroy .mutex 3).1 == none
#guard match (noteR (noteR [] .init .cond 3).2 .init .mutex 3).1 with
  | some (.unknown _) => true
  | _ => false
-- An object it does not hold: a destruction is UB unless its words are all zero, then `zero`, and
-- registered destroyed (a later use is UB, an initialisation goes on); an initialisation of one
-- whose words are all zero is `zero` too.
#guard (noteR [] .destroy .cond 5).1 == none
#guard let (seen, os) := noteR [] .destroy .cond 5 true
  seen == some .zero && (noteR os .use .cond 5).1 == none &&
    (noteR os .init .cond 5).1 == some .known
#guard (noteR [] .init .mutex 6 true).1 == some .zero
-- A block's lifetime ends: its objects go, and an initialisation is a new object's.
#guard (noteR (Registry.drop (noteR [] .init .mutex 4).2 (· == 4)) .init .mutex 4).1 == some .known

/-- Whether the words of the object of kind `k` at `q` in the memory `m` are all zero, as a note
reads them (`ObjKind.words`, at the toy's layout). -/
def zeroAt (m : Nat → Nat) (k : ObjKind) (q : Nat) : Bool :=
  (ObjKind.words Lay k q).all fun (w, p) => word w { words := m } p == 0

-- A condition variable that no call has written is all zero; one that `Cond.init` initialised is
-- not, its record withdrawn. At an address the registry does not hold, as a copy's, a use of the
-- second is UB and an initialisation of it `known`, where all zero words give `zero`.
#guard zeroAt (fun _ => 0) .cond 3 && (noteR [] .use .cond 3 true).1 == some .zero
#guard explore 10 (start [[.condInit 3]]) |>.all fun (_, _, ws) =>
  let z := zeroAt (fun a => ws.getD a 0) .cond 3
  !z && (noteR [] .use .cond 3 z).1 == none && (noteR [] .init .cond 3 z).1 == some .known

/-! ### A call's step noted (`noted`)

The toy's accesses with a note that reads a fixed registry: the registry's UB thrown, else what it
saw (the registry after the note is not kept). -/

/-- The toy's accesses, noting in the fixed registry `os`, the object's words all zero when
`zero`. -/
def AR (os : List (Obj Nat)) (zero : Bool := false) : SyncOps Err St Nat Mem Nat (Nat × Bool) :=
  { A with
    note := fun name n k q =>
      match Registry.note os name n k q zero with
      | .ok (seen, _) => pure (some seen)
      | .error why => throw (.ub why) }

/-- How a computation of the toy ends, from a memory of zeros: its error or its value. -/
def outcome (x : M Nat) : Option (Except Err Nat) :=
  match SemM.run x Orc.zero { mem := { words := fun _ => 0 } } with
  | .ret _ (r, _) => some r
  | .div _ => none

-- The registry's UB comes first: a use of a mutex never initialised, whose step is UB too.
#guard match outcome (noted (AR []) "f" .use .mutex 1 none (throw (.ub "step"))) with
  | some (.error (.ub why)) => why != "step"
  | _ => false
-- When the registry cannot tell (a mutex initialised over a live condition variable), the step's
-- UB comes first, and a step that goes on is outside the model.
#guard match outcome (noted (AR [⟨3, .cond, false⟩]) "f" .init .mutex 3 none (throw (.ub "step")))
    with
  | some (.error (.ub why)) => why == "step"
  | _ => false
#guard match outcome (noted (AR [⟨3, .cond, false⟩]) "f" .init .mutex 3 none (pure 7)) with
  | some (.error (.unsupported _)) => true
  | _ => false
-- An object never initialised whose words are all zero: read as the registry does, the step goes
-- on; refused, it is outside the model.
#guard match outcome (noted (AR [] true) "f" .use .mutex 1 none (pure 7)) with
  | some (.ok 7) => true
  | _ => false
#guard match outcome (noted (AR [] true) "f" .use .mutex 1 (some "refused") (pure 7)) with
  | some (.error (.unsupported why)) => why == "refused"
  | _ => false
-- Refused, a step's own UB still comes first.
#guard match outcome (noted (AR [] true) "f" .use .mutex 1 (some "refused") (throw (.ub "step")))
    with
  | some (.error (.ub why)) => why == "step"
  | _ => false
-- With no registry (`A`'s default note), a noted step is the step.
#guard match outcome (noted A "f" .use .mutex 1 (some "refused") (pure 7)) with
  | some (.ok 7) => true
  | _ => false

/-- `noted_rets`: a noted step returns what the step returns. -/
example : Rets (· = 7) (noted (AR []) "f" .use .mutex 1 none (pure 7 : M Nat)) :=
  noted_rets (Rets.pure rfl)

/-- `noted_tickRead`: a note that reads a fixed registry reads no oracle. -/
example : TickRead (noted (AR [] true) "f" .use .mutex 1 none (pure 7 : M Nat)) :=
  noted_tickRead (TickRead.pure _) (TickRead.pure _)

/-! ### The protocols with a registry

The toy keeps a registry in its shared memory, one word per object at address `100` plus the
object's (`regAt`), so that a note and the step it precedes are one move of the pool (`AM`). A
thread notes each call at its first step, the all-zero reading as the registry's (`noted`), as a
language that keeps a registry does; the guard, which no call initialises, is not noted
(`stepR`). -/

/-- A registry's entry in one word: `0` none, `1` a live mutex, `2` a destroyed one, `3` a live
condition variable, `4` a destroyed one. -/
def regCode : Option (Obj Nat) → Nat
  | none => 0
  | some o => (if o.kind == .mutex then 1 else 3) + (if o.destroyed then 1 else 0)

/-- The registry that the word `w` codes (`regCode`) for the object at `key`. -/
def regObjs (key : Nat) : Nat → List (Obj Nat)
  | 1 => [⟨key, .mutex, false⟩]
  | 2 => [⟨key, .mutex, true⟩]
  | 3 => [⟨key, .cond, false⟩]
  | 4 => [⟨key, .cond, true⟩]
  | _ => []

/-- Where the registry keeps the entry of the object at `key`. -/
def regAt (key : Nat) : Nat := 100 + key

/-- **The toy's accesses with a registry in the shared memory**: a note reads the object's entry
and its words (`ObjKind.words`), runs `Registry.note`, and writes the entry back; the registry's UB
thrown. -/
def AM : SyncOps Err St Nat Mem Nat (Nat × Bool) :=
  { A with
    note := fun name n k q => do
      let zero ← (ObjKind.words Lay k q).allM fun (w, p) => do return (← rdW w p) == 0
      match Registry.note (regObjs q (← rd (regAt q))) name n k q zero with
      | .ok (seen, os) =>
        wr (regAt q) (regCode (os.find? (·.key == q)))
        pure (some seen)
      | .error why => throw (.ub why) }

/-- The call that a thread's next step begins, if any: its name, what it does to the object, the
object's kind and address. A pending call's later steps, a plain access, a wait whose register is
not `0` and the guard's calls begin none. -/
def Ctl.call (c : Ctl) : Option (String × Note × ObjKind × Nat) :=
  match c.pend, c.ops with
  | none, op :: _ =>
    match op with
    | .lock q => some ("pthread_mutex_lock", .use, .mutex, q)
    | .unlock q => some ("pthread_mutex_unlock", .use, .mutex, q)
    | .trylock q => some ("pthread_mutex_trylock", .use, .mutex, q)
    | .destroy q => some ("pthread_mutex_destroy", .destroy, .mutex, q)
    | .mutexInit q => some ("pthread_mutex_init", .init, .mutex, q)
    | .waitWhile cv _ _ => if c.r = 0 then some ("pthread_cond_wait", .use, .cond, cv) else none
    | .wait cv _ => some ("pthread_cond_wait", .use, .cond, cv)
    | .signal cv => some ("pthread_cond_signal", .use, .cond, cv)
    | .broadcast cv => some ("pthread_cond_broadcast", .use, .cond, cv)
    | .condInit cv => some ("pthread_cond_init", .init, .cond, cv)
    | .condDestroy cv => some ("pthread_cond_destroy", .destroy, .cond, cv)
    | _ => none
  | _, _ => none

/-- **A thread's step with its call noted**: the note of the call that the step begins
(`Ctl.call`), then the toy's step, in one move. The toy's step runs on `A`, which differs from `AM`
only in the note, and the protocols never call the note. -/
def stepR (i : Tid) (c : Ctl) : M (Next St Mem Ctl Nat) :=
  match c.call with
  | some (name, n, k, q) => noted AM name n k q none (step i c)
  | none => step i c

/-- The toy program with the registry. -/
def progR : Prog St Mem Err Nat Ctl Nat Unit := { L, step := stepR }

/-- Storage whose counter is `2` and that the registry does not hold, as storage that held a
condition variable before its lifetime ended (`Registry.drop`): initialised as a condition
variable, then the flag set and a signal under the mutex. -/
def reused : List Op := [.store 3 2, .condInit 3, .lock 1, .store 7 1, .signal 3, .unlock 1]

-- A waiter beside it, with the registry: every interleaving ends with both threads done or a fault,
-- so no wake-up is lost. A wait noted before the initialisation finds words not all zero at an
-- address the registry does not hold, UB; one noted after it reads the zeroed counter and counts
-- itself on the zeroed count, since the initialisation's noted first step is its store. In the
-- other order, the record withdrawn first and the store second, a wait could begin between them,
-- count itself, read the counter `2`, and have its count zeroed and the counter set back under
-- it.
#guard (explore 80 (start [waiter, reused]) progR).all fun (rs, f, _) =>
  f.isSome || rs.all Option.isSome
#guard (explore 80 (start [waiter, reused]) progR).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_wait: not an initialised condition variable (never \
    initialised, or a copy: POSIX XSH 2.9.9)"))

/-! ### What a registry reports between a call's steps

One interleaving is run by naming the thread of each move (`sched`, `ends`). -/

/-- **One interleaving** of the program `p`, at the oracle `o` (`orc` by default): the threads at
the positions `js` of `start`'s list move in that order. The configuration at the end and the fault
that ended it, if any; `none` when a thread named cannot move, or a fault comes before the last
move. -/
def sched (p : Prog St Mem Err Nat Ctl Nat Unit) (k : Cfg St Mem Nat Ctl Nat) (js : List Nat)
    (o : POrc := orc) : Option (Cfg St Mem Nat Ctl Nat × Option (Fault Err)) :=
  match js with
  | [] => some (k, none)
  | j :: js =>
    match move p o k (startId j) with
    | some (.ret _ (.ok (), k')) => sched p k' js o
    | some (.ret _ (.error f, k')) => if js.isEmpty then some (k', some f) else none
    | _ => none

/-- How one interleaving ends (`sched`): the threads' results, the fault, whether no thread can
move (each has finished or waits for good, so the pool stops), and the words at `0`–`9`. -/
def ends (p : Prog St Mem Err Nat Ctl Nat Unit) (k : Cfg St Mem Nat Ctl Nat) (js : List Nat)
    (o : POrc := orc) : Option (List (Option Nat) × Option (Fault Err) × Bool × List Nat) :=
  (sched p k js o).map fun (k', f) =>
    (k'.thr.map explore.res, f, k'.readyList.isEmpty, (List.range 10).map k'.mem.words)

-- A waiter and a signaller with the registry: every interleaving ends as without it.
#guard (explore 70 (start [waiter, signaller]) progR).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[7]? == some 1 && ws[1]? == some 0 && ws[4]? == some 0

/-- The registry's report of a second initialisation of a condition variable. -/
def initTwice : String :=
  "pthread_cond_init: an initialised condition variable (POSIX: initialising an initialised \
    object is undefined)"

-- An initialisation while a waiter is counted is undefined behaviour at its note, before its
-- store. Over every interleaving, no interleaving reaches the waiter's own report at its return
-- (`Cond.leave`, which the same program has without the registry, above), and some has the
-- registry's.
#guard (explore 70 (start [held, [.lock 1, .unlock 1, .condInit 3, .signal 3]]) progR).all
  fun (_, f, _) => f.isNone || f == some (.err (.ub initTwice))
#guard (explore 70 (start [held, [.lock 1, .unlock 1, .condInit 3, .signal 3]]) progR).any
  fun (_, f, _) => f == some (.err (.ub initTwice))
-- On one interleaving: the waiter counts itself and blocks (seven moves), then the other thread
-- locks, unlocks and initialises. The initialisation faults at its note, and its store has not
-- run: the count is still `1`, the record and the mutex's name the waiter's.
#guard ends progR (start [held, [.lock 1, .unlock 1, .condInit 3, .signal 3]])
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1] ==
  some ([none, none], some (.err (.ub initTwice)), false, [0, 0, 1, 0, 1, 1, 0, 0, 0, 0])

-- Destroying the condition variable the waiter is blocked on faults on every interleaving, as
-- without the registry.
#guard (explore 50 (start [held, [.lock 1, .unlock 1, .condDestroy 3]]) progR).all fun (_, f, _) =>
  f.isSome

/-- A waiter that signals first, so that its wait reads the counter `2`. -/
def waiter2 : List Op := .signal 3 :: waiter

/-- One interleaving of `waiter2`, a second thread and the signaller: the waiter's first `w` moves
(its signal, lock and load, then its wait's steps: `Cond.wait`, which counts it, `Cond.read`,
`Cond.bind`, `Cond.mark`, `Cond.use`, `Cond.release`, nine moves to its block), `n` moves of the
second thread, the waiter's other moves up to its block, then the signaller whole. -/
def escape (w n : Nat) : List Nat :=
  List.replicate w 0 ++ List.replicate n 1 ++ List.replicate (9 - w) 0 ++ [2, 2, 2, 2, 2]

/-- A destruction and an initialisation, then the flag set and a signal under the mutex, after a
first signal. -/
def reinitSignal : List Op :=
  [.signal 3, .condDestroy 3, .condInit 3, .lock 1, .store 7 1, .signal 3, .unlock 1]

-- A wait counts itself at its first step, before it reads the counter, so a destruction during the
-- wait finds it counted (its last step ends the run) or the wait finds the destroyed count: no
-- initialisation after a destruction reaches a wait that read the counter before it. With the
-- counter read first, a destruction between the read and the count, then an initialisation, would
-- leave the destruction during the wait unreported, with or without the registry, the waiter
-- counting itself on the new object with the old one's counter in its record. Every interleaving
-- ends with both threads done or a fault, and some with the wait's own report of the destroyed
-- count.
#guard (explore 80 (start [waiter, reinitSignal]) progR).all fun (rs, f, _) =>
  f.isSome || rs.all Option.isSome
#guard (explore 80 (start [waiter, reinitSignal])).all fun (rs, f, _) =>
  f.isSome || rs.all Option.isSome
#guard (explore 80 (start [waiter, reinitSignal])).any fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_wait: a destroyed condition variable"))

-- A destruction right after the wait's first step: the destruction finds the waiter counted, but
-- the record is still an earlier one's (here memory never written, `0`, beside the counter `2`), so
-- its last step says outside the model; on the interleaving where the waiter reads the counter
-- between the destruction's exchange of the counter and its last step, the waiter finds it
-- destroyed, UB. With or without the registry.
#guard match ends progR (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    [0, 0, 0, 0, 1, 1, 1] with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false
#guard match ends progR (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    [0, 0, 0, 0, 1, 1, 0] with
  | some (_, f, _, _) => f == some (.err (.ub "pthread_cond_wait: a destroyed condition variable"))
  | none => false
#guard match ends prog (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    [0, 0, 0, 0, 1, 1, 1] with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false
-- A destruction after the wait's read and its name: outside the model, the record still `0`; where
-- the waiter records its start (`2`, the counter) before the destruction's last step, UB. A read
-- before the destruction's exchange of the counter cannot find it destroyed.
#guard match ends prog (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    [0, 0, 0, 0, 0, 0, 1, 1, 1] with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false
#guard match ends prog (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1] with
  | some (_, f, _, _) =>
    f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
  | none => false
-- The destruction right after the count, on the other records the waiter may meet: on an object no
-- call initialised, with no signal, the record `0` equals the counter, UB; after an initialisation,
-- the record withdrawn, `unsupported`.
#guard match ends prog (start [held, [.condDestroy 3]]) [0, 0, 1, 1, 1] with
  | some (_, f, _, _) =>
    f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
  | none => false
#guard match ends prog (start [held, [.condInit 3, .condDestroy 3]]) [1, 1, 0, 0, 1, 1, 1] with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false
-- The destruction and the initialisation before the wait's first step: the whole wait runs on the
-- new object, and the signaller wakes it: every thread ends, the waiter's register at its unlock's
-- status.
#guard match ends progR (start [waiter2, [.condDestroy 3, .condInit 3], signaller])
    (escape 3 5 ++ List.replicate 8 0) with
  | some (rs, f, stop, _) => rs == [some 0, some 0, some 0] && f.isNone && stop
  | none => false

-- The initialisation alone: with the registry, UB at its note, wherever it falls in the wait.
-- Without it, between the wait's count and its read, the store zeroes the count under the waiter,
-- which reads the new counter, is woken by the signal, and finds the count `0` when it leaves, UB;
-- after the read, the store sets the counter back under the waiter and zeroes its count, but the
-- signal after it still wakes the waiter, which is in the queue: no wake-up is lost, and the waiter
-- finds the count `0` when it leaves, UB (its resumption, its wake-up's step, its leave of the
-- mutex's users, then its leave of the waiters).
#guard match ends progR (start [waiter2, [.condInit 3], signaller]) [0, 0, 0, 0, 1] with
  | some (_, f, _, _) => f == some (.err (.ub initTwice))
  | none => false
#guard match ends prog (start [waiter2, [.condInit 3], signaller])
    (escape 4 3 ++ [0, 0, 0, 0]) with
  | some (_, f, _, _) => f == some (.err (.ub
      "pthread_cond_wait: the condition variable was initialised during the wait"))
  | none => false
#guard match ends prog (start [waiter2, [.condInit 3], signaller])
    (escape 5 3 ++ [0, 0, 0, 0]) with
  | some (_, f, _, _) => f == some (.err (.ub
      "pthread_cond_wait: the condition variable was initialised during the wait"))
  | none => false

-- The other escape: an initialisation that begins between the two steps of a destruction that
-- counted no waiter goes on, since the registry has the object destroyed; the destruction's last
-- step marks the counter destroyed over the initialisation's store, so the next call, a signal, is
-- undefined behaviour, although the registry holds the object initialised.
#guard match ends progR (start [[.condDestroy 3], [.condInit 3, .signal 3]]) [0, 1, 0, 1, 1] with
  | some (_, f, _, _) =>
    f == some (.err (.ub "pthread_cond_signal: a destroyed condition variable"))
  | none => false

-- The initialisation's withdrawal of the record, on one interleaving of `staleStart`: the waiter
-- counts itself and reads the counter after the initialisation and the signal, and the destruction
-- runs before it records its start. The record, withdrawn, does not show it blocked: `unsupported`.
-- The record from before (`2`, equal to the counter) said UB, which the destruction during the
-- waiter's call is in POSIX: the withdrawal weakens the verdict here (109 of the 1734 interleavings
-- of `staleStart` go from UB to `unsupported`). Where the waiter records first, UB.
#guard match ends prog staleStart [0, 0, 0, 1, 1, 1, 0, 0, 0] with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false
#guard match ends prog staleStart [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] with
  | some (_, f, _, _) =>
    f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
  | none => false

/-! ## A waiter in the queue

A waiter in the condition variable's queue is blocked on it: a destruction, or a wait with another
mutex, that finds one is UB, whatever the record says (`Cond.blocked`, `Cond.clashCounter`). A
waiter that a signal woke is out of the queue: POSIX calls it unblocked, though it is counted until
it returns. Each run is one interleaving (`ends`), the waiters `held`. -/

/-- A thread that signals the condition variable at `3` once under the mutex at `1`, then destroys
it. -/
def signalDestroy : List Op := [.lock 1, .signal 3, .unlock 1, .condDestroy 3]

-- The waiter the signal woke, on the interleaving where it blocks (seven moves) before the signal:
-- dequeued and not returned, it is still counted, and the record (`0`) is not the counter (`2`):
-- `unsupported`, as POSIX lets a destruction pass a woken waiter (`Cond.blocked`).
#guard match ends prog (start [held, signalDestroy]) (List.replicate 7 0 ++ List.replicate 6 1)
    with
  | some (_, f, _, _) => f == some (.err (.unsupported
      "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"))
  | none => false

-- Two waiters and one signal, then a destruction: both block (seven moves each), the signal wakes
-- one and leaves the other in the queue, blocked, so the destruction is UB (`Cond.blocked` reads
-- the queue). The record (`0`, the second waiter's) is not the counter (`2`): by the record alone,
-- outside the model.
#guard match ends prog (start [held, held, signalDestroy])
    (List.replicate 7 0 ++ List.replicate 7 1 ++ List.replicate 6 2) with
  | some (_, f, _, _) =>
    f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
  | none => false

/-- A thread that signals the condition variable at `3` once under the mutex at `1`, then waits on
it with the mutex at `10`. -/
def twoWaitersClash : List Op := [.lock 1, .signal 3, .unlock 1, .lock 10, .wait 3 10]

-- Likewise, a wait with another mutex after two waiters and one signal: the signal leaves one in
-- the queue, so the wait is UB (`Cond.clashCounter` reads the queue), although the record (`0`)
-- equals neither the counter its wait began at nor the counter now (both `2`).
#guard match ends prog (start [held, held, twoWaitersClash])
    (List.replicate 7 0 ++ List.replicate 7 1 ++ List.replicate 9 2) with
  | some (_, f, _, _) => clashUB f
  | none => false

/-! ## A spurious wake-up beside the queue

POSIX lets a wait return without a signal. The waiter's oracle chooses it at the release
(`Cond.release`), before the waiter enters the queue, which has no spurious wake-up of its own
(`Cond.queueRules`): the waiter frees the mutex and stays out of the queue, then withdraws its
record (`Cond.spur`), retakes the mutex, and its wait returns `0`. At `spurOrc` the first thread
takes that path at each of its waits. -/

/-- **The pool oracle of a spurious wake-up**: the first thread's internal choices all answer `1`
(`decBool`: wake), so each of its waits wakes spuriously at the release; the other threads' answer
`0`, as at `orc`. -/
def spurOrc : POrc :=
  ⟨fun t => if t = startId 0 then ⟨fun _ => 1, fun _ => 0⟩ else Orc.zero, fun _ => 0⟩

/-- The mutex's word at `1` and the waiters in the queue of the condition variable at `3`, at the
start and after each move of one interleaving (`sched`) at the oracle `o`; `none` from a move that
cannot be made, or past a fault. -/
def lockQueue (k : Cfg St Mem Nat Ctl Nat) (js : List Nat) (o : POrc) :
    List (Option (Nat × List Tid)) :=
  (List.range (js.length + 1)).map fun n =>
    (sched prog k (js.take n) o).map fun (k', _) => (k'.mem.words 1, k'.mem.qs.waiters 3)

/-- **Whether `ok` holds at every configuration of every interleaving** of the toy's program at the
oracle `o`, within `fuel` moves: the start, the configuration after each move, and the one a fault
ends. -/
def everywhere (o : POrc) (ok : Cfg St Mem Nat Ctl Nat → Bool) :
    (fuel : Nat) → Cfg St Mem Nat Ctl Nat → Bool
  | 0, k => ok k
  | n + 1, k => ok k && k.readyList.all fun i =>
    match move prog o k i with
    | some (.ret _ (.ok (), k')) => everywhere o ok n k'
    | some (.ret _ (.error _, k')) => ok k'
    | _ => true

/-- Whether thread `t` is out of the queue of the condition variable at `3`: neither waiting there
nor dequeued by a signal and not yet resumed (`QueueState.Idle` at that key). -/
def outOfQueue (t : Tid) (k : Cfg St Mem Nat Ctl Nat) : Bool :=
  !(k.mem.qs.waiters 3).contains t && !k.mem.qs.woken.contains t

/-- A waiter that takes the mutex at `1` and waits once on the condition variable at `3`, keeping
the mutex: its result is the wait's status. -/
def waitOnce : List Op := [.lock 1, .wait 3 1]

-- Alone, at `spurOrc`: the release frees the mutex (`0`) and the waiter stays out of the queue; the
-- next step withdraws its record (at `8`, from the counter `0` to `1`), the relock takes the mutex
-- again (the main thread's owner word, `1`), and the wait returns `0`, the mutex's users (`2`) and
-- the count of waiters (`4`) back to `0`. Twelve moves, the last the thread's end.
#guard lockQueue (start [waitOnce]) (List.replicate 12 0) spurOrc ==
  [0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1].map fun w => some (w, [])
#guard ends prog (start [waitOnce]) (List.replicate 12 0) spurOrc ==
  some ([some 0], none, true, [0, 1, 0, 0, 0, 1, 0, 0, 1, 0])
-- At `orc`, the release enters the queue in the same step, and no signal comes: after seven moves
-- the waiter is blocked for good, in the queue, the mutex free, and the pool stops.
#guard (lockQueue (start [waitOnce]) (List.replicate 7 0) orc).getLast? ==
  some (some (0, [startId 0]))
#guard ends prog (start [waitOnce]) (List.replicate 7 0) ==
  some ([none], none, true, [0, 0, 1, 0, 1, 1, 0, 0, 0, 0])
#guard ends prog (start [waitOnce]) (List.replicate 8 0) == none

/-- A thread that signals the condition variable at `3` once under the mutex at `1`. -/
def signalOnce : List Op := [.lock 1, .signal 3, .unlock 1]

-- Every interleaving of the waiter `held` and `signalOnce` at `spurOrc`: the waiter is never in the
-- queue, and both threads end, no fault, the mutex free and no waiter counted, whether the signal
-- comes before the waiter's release or after it. At `orc`, a signal before the release wakes no
-- one, as in POSIX, and the waiter is blocked for good.
#guard everywhere spurOrc (outOfQueue (startId 0)) 40 (start [held, signalOnce])
#guard (explore 40 (start [held, signalOnce]) prog spurOrc).all fun (rs, f, ws) =>
  rs.all Option.isSome && f.isNone && ws[1]? == some 0 && ws[4]? == some 0
#guard (explore 40 (start [held, signalOnce])).any fun (rs, f, _) =>
  rs == [none, some 0] && f.isNone

/-- One interleaving of two waiters `held`, the first waking spuriously at `spurOrc`, and a third
thread: the first waiter to its release (seven moves), the second to its block in the queue (seven
moves), the first to its end (six: its wake-up, relock, leave of the mutex's users, leave of the
waiters, unlock, end), then the third thread's `n` moves. -/
def spurBeside (n : Nat) : List Nat :=
  List.replicate 7 0 ++ List.replicate 7 1 ++ List.replicate 6 0 ++ List.replicate n 2

-- The first waiter never enters the queue, the second is in it from its release to the signal,
-- which wakes it and not the one that woke spuriously: every thread ends, each wait returning `0`.
-- At `orc` the first waiter is in the queue too, and cannot move on.
#guard (lockQueue (start [held, held, signalOnce]) (spurBeside 4 ++ List.replicate 6 1)
    spurOrc).map (·.map (·.2)) ==
  List.replicate 14 (some []) ++ List.replicate 8 (some [startId 1]) ++ List.replicate 9 (some [])
#guard ends prog (start [held, held, signalOnce]) (spurBeside 4 ++ List.replicate 6 1) spurOrc ==
  some ([some 0, some 0, some 0], none, true, [0, 0, 0, 2, 0, 1, 0, 0, 1, 0])
#guard ends prog (start [held, held, signalOnce]) (spurBeside 4 ++ List.replicate 6 1) == none

-- A destruction instead of the signal: the first waiter's withdrawal took the second's record with
-- its own (both the counter, `0`), so by the record alone the destruction is outside the model, but
-- the second waiter is in the queue: UB (`Cond.blocked`).
#guard match ends prog (start [held, held, [.condDestroy 3]]) (spurBeside 3) spurOrc with
  | some (rs, f, _, ws) => rs[0]? == some (some 0) && ws[8]? == some 1 &&
      f == some (.err (.ub "pthread_cond_destroy: threads wait on the condition variable"))
  | none => false

end FVM.Tests.SyncObjects.Toy
