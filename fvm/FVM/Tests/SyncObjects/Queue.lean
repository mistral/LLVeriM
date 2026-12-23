import FVM.Libraries.SyncObjects.WaitQueue

/-!
# The wait queue on a toy instance, every interleaving explored

A toy instance of the wait queue (`FVM.SyncObjects.WaitQueue`): shared memory is a `32`-bit word at
each natural address, the queues (keyed by address) and a log of the accesses in run order (`Mem`);
each access is one pool step, so the memory is sequentially consistent. Two instances of the
queue's operations: `Qo` for `QueueParams.ordered` (WebAssembly), whose ghost update is a
read-modify-write of the key's ghost word at `1000` past it (`gw`) and whose wait's read is always
bracketed by two ghost updates (`QueueParams.syncOnMismatch`), which it proves
(`Qo_sync : QueueOps.SyncSpec`); `Qm` for `ordered` without `syncOnMismatch` (`pm`), whose read is
bracketed when it finds the expected value (`Qm_sync`); and `Ql` for `QueueParams.loose` (the
futex, C++20), whose read is the plain load (`Ql_plain : QueueOps.PlainSpec`). A thread
runs a list of operations (`Op`): a wait, a notify, a store, a spin loop, C++20's wait loop, and a
test-only helper that blocks until enough threads wait.

Every interleaving of a few threads is explored (`explore`), and the outcomes checked. An
interleaving the bound on moves cuts is reported, flagged (`Out.outOfFuel`), rather than dropped,
and every check over every interleaving checks that none was cut, except those of C++20's wait
loop, whose spurious wake-ups make some interleavings endless: they read a prefix on purpose.

WebAssembly (`QueueParams.ordered`):
* **no lost wake-up**: a wait's read and its enqueue are one step, so a notify that follows a
  store of another value either finds the waiter queued or the waiter finds the new value;
* **oldest first**: a notify of one wakes the oldest waiter, the other blocks for good;
* **the count**: a notify returns how many it woke, at most as many as wait, and empties the queue
  when it asks for more; with no count it wakes every waiter;
* **another value**: a wait whose read finds another value returns at once, queues nothing;
* **timeouts**: a timed wait alone times out, an untimed one blocks for good; a waiter that timed
  out is not counted by a notify, and one counted does not time out;
* **the ghost updates**: the enqueueing wait's read sits between two, its leave makes one, a notify
  one, and a wait that finds another value two around its read; without `syncOnMismatch` (`pm`),
  that wait makes none.

The futex and C++20 (`QueueParams.loose`):
* **any order**: the notifier's oracle chooses which waiter it wakes, which oldest first forbids;
* **spurious wake-ups**: an untimed wait alone returns as left;
* **no ghost update** in any run;
* **C++20's wait loop** ends once a store and a notify follow, with one waiter or two.
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Queue

open FVM FVM.Memory FVM.Concurrency
open FVM.Memory.WeakModels (C11Ord)

/-- The toy's errors: none of its steps raises one. -/
inductive Err where
  | ub (why : String)
  deriving DecidableEq, Repr

/-- An entry of the log: a read, a write or a read-modify-write of the word at `q`. -/
inductive Ent where
  | read (q : Nat)
  | write (q : Nat)
  | rmw (q : Nat)
  deriving DecidableEq, Repr

/-- Whether an entry is a ghost update. -/
def Ent.isGhost : Ent → Bool
  | .rmw q => decide (1000 ≤ q)
  | _ => false

/-- Shared memory: a `32`-bit word at each natural address, the queues keyed by address, and the
log of the accesses, oldest first. -/
structure Mem where
  words : Nat → Nat
  qs : QueueState Nat
  log : List Ent

/-- The start's memory: zeros, no waiter, nothing logged. -/
def mem0 : Mem := ⟨fun _ => 0, QueueState.empty, []⟩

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

/-- Append `e` to the log. -/
def logE (e : Ent) : M Unit :=
  modify fun s => { s with mem := { s.mem with log := s.mem.log ++ [e] } }

/-- The word at `q`, not logged. -/
def peek (q : Nat) : M Nat := do return (← get).mem.words q

/-- Write `x` at `q`, not logged. -/
def poke (q x : Nat) : M Unit :=
  modify fun s =>
    { s with mem := { s.mem with words := fun a => if a = q then x else s.mem.words a } }

/-- **The toy's accesses**: each is one step of the pool on the word at its pointer, whatever its
width (the tests use `32` bits); a load logs a read, a store a write, the others a
read-modify-write. The value read and, for a compare-exchange, whether it wrote. -/
def A : Atomics Err St Nat Mem Nat (Nat × Bool) where
  acc a := match a with
    | .cas _ q x y _ _ => do
      let v ← peek q
      logE (.rmw q)
      if v = x.toNat then
        poke q y.toNat
        return (v, true)
      else return (v, false)
    | .rmw op w q x _ => do
      let v ← peek q
      let n : BitVec w := match op with
        | .xchg => x
        | .add => BitVec.ofNat w v + x
        | .sub => BitVec.ofNat w v - x
      logE (.rmw q)
      poke q n.toNat
      return (v, true)
    | .load _ q _ => do
      logE (.read q)
      return (← peek q, true)
    | .store _ q x _ => do
      logE (.write q)
      poke q x.toNat
      return (0, true)
  int w v := pure (BitVec.ofNat w v.1)

/-- The queues in the shared memory. -/
def getQs : M (QueueState Nat) := do return (← get).mem.qs

/-- Replace the queues in the shared memory. -/
def setQs (s : QueueState Nat) : M Unit :=
  modify fun st => { st with mem := { st.mem with qs := s } }

/-- The ghost word of the queue at `k`: `1000` past it, no address the tests use. -/
def gw (k : Nat) : Nat := 1000 + k

/-- The ghost update of the queue at `k`: an addition of `0` to its ghost word, sequentially
consistent, through the toy's accesses. -/
def ghostUpd (k : Nat) : M Unit := do
  let _ ← A.acc (.rmw .add 32 (gw k) 0 .seqCst)
  pure ()

/-- **The queue's operations for `QueueParams.ordered`**: keys are addresses, a ghost update is
`ghostUpd`, and every wait's read is bracketed by two ghost updates of its key
(`QueueParams.syncOnMismatch`). -/
def Qo : QueueOps Err St Nat Mem Nat Nat where
  key := id
  get := getQs
  set := setQs
  stateAt m := m.qs
  ghost := ghostUpd
  load w q o x := do
    ghostUpd q
    let v ← QueueOps.loadOf A w q o x
    ghostUpd q
    return v

/-- **The queue's operations for `ordered` without `QueueParams.syncOnMismatch`** (`pm`): as `Qo`,
but the wait's read looks at the word with no access first: when it holds the expected value, the
read is bracketed by two ghost updates of its key; otherwise it is the load alone. -/
def Qm : QueueOps Err St Nat Mem Nat Nat :=
  { Qo with
    load := fun w q o x => do
      if BitVec.ofNat w (← peek q) = x then
        ghostUpd q
        let v ← QueueOps.loadOf A w q o x
        ghostUpd q
        return v
      else QueueOps.loadOf A w q o x }

/-- WebAssembly's rules with a wait that finds another value no queue event. -/
def pm : QueueParams := { QueueParams.ordered with syncOnMismatch := false }

/-- **The queue's operations for `QueueParams.loose`**: as `Qo`, the wait's read the toy's load
(`QueueOps.loadOf`). -/
def Ql : QueueOps Err St Nat Mem Nat Nat := { Qo with load := QueueOps.loadOf A }

/-! ## Where the ghost updates fall: the two specifications -/

/-- A ghost update changes no word but its ghost word. -/
theorem ghostUpd_run (k : Nat) (orc : Orc) (s : St) :
    ∃ s', (ghostUpd k).run orc s = .ret [] (.ok (), s') ∧
      ∀ a, a ≠ gw k → s'.mem.words a = s.mem.words a :=
  ⟨_, rfl, fun a ha => by simp [ha]⟩

/-- The plain load reads the word, changing no word. -/
theorem loadOf_run (w q : Nat) (o : C11Ord) (x : BitVec w) (orc : Orc) (s : St) :
    ∃ s', (QueueOps.loadOf A w q o x).run orc s =
      .ret [] (.ok (BitVec.ofNat w (s.mem.words q)), s') ∧ s'.mem.words = s.mem.words :=
  ⟨_, rfl, rfl⟩

/-- **`Qo` places its ghost updates as `QueueParams.ordered` asks**: each is a sequentially
consistent addition of `0` to its key's ghost word, and every wait's read is bracketed. -/
theorem Qo_sync : Qo.SyncSpec A gw true where
  ghost_eq _ := rfl
  ghost_inj k k' h := by simp only [gw] at h; omega
  load_run _ _ _ _ _ _ := .inl ⟨rfl, .inl rfl⟩

/-- **`Qm` places its ghost updates as `pm` asks**: each is a sequentially consistent addition of
`0` to its key's ghost word, and the wait's read is bracketed exactly when it finds the expected
value. -/
theorem Qm_sync : Qm.SyncSpec A gw false where
  ghost_eq _ := rfl
  ghost_inj k k' h := by simp only [gw] at h; omega
  load_run w q o x orc s := by
    have hq : q ≠ gw q := by simp only [gw]; omega
    have hl : (Qm.load w q o x).run orc s =
        (if BitVec.ofNat w (s.mem.words q) = x then (do
          ghostUpd q
          let v ← QueueOps.loadOf A w q o x
          ghostUpd q
          return v) else QueueOps.loadOf A w q o x : M (BitVec w)).run orc s := by
      have hp : (peek q).run orc s = .ret [] (.ok (s.mem.words q), s) := rfl
      show (peek q >>= _).run orc s = _
      rw [SemM.run_bind, hp, FVM.T.ret_bind, FVM.T.prepend_nil]
    by_cases hx : BitVec.ofNat w (s.mem.words q) = x
    · left
      refine ⟨?_, .inr ?_⟩
      · rw [hl]
        simp only [hx, ↓reduceIte]
        rfl
      · obtain ⟨s₁, h₁, e₁⟩ := ghostUpd_run q orc s
        obtain ⟨s₂, h₂, e₂⟩ := loadOf_run w q o x orc s₁
        obtain ⟨s₃, h₃, -⟩ := ghostUpd_run q orc s₂
        refine ⟨[], s₃, ?_⟩
        show (ghostUpd q >>= fun _ => QueueOps.loadOf A w q o x >>= fun v =>
          ghostUpd q >>= fun _ => pure v).run orc s = _
        rw [SemM.run_bind, h₁]
        simp only [FVM.T.ret_bind]
        rw [SemM.run_bind, h₂]
        simp only [FVM.T.ret_bind]
        rw [SemM.run_bind, h₃]
        simp only [FVM.T.ret_bind, SemM.run_pure, e₁ q hq, hx]
        rfl
    · right
      refine ⟨rfl, ?_, ?_⟩
      · rw [hl]
        simp only [hx, ↓reduceIte]
      · rintro ⟨l, s', h⟩
        obtain ⟨s₂, h₂, -⟩ := loadOf_run w q o x orc s
        rw [h₂] at h
        cases h
        exact hx rfl

/-- **`Ql`'s read is its plain load**, with no ghost update. -/
theorem Ql_plain : Ql.PlainSpec A := fun _ _ _ _ => rfl

/-- A thread's operations. -/
inductive Op where
  /-- a wait on the word at `q` expecting `x`, timed when `timed`; WebAssembly's code of its end
  in the register: woken `0`, not equal `1`, left (timed out) `2` -/
  | wait (q x : Nat) (timed : Bool)
  /-- a notify at `q` asking to wake `n?` waiters (`none`: every one); the count in the register -/
  | notify (q : Nat) (n? : Option Nat)
  /-- an atomic store of `v` at `q`; the register unchanged -/
  | store (q v : Nat)
  /-- a spin loop until the word at `q` is `v`: a load of it, and while it is another value, a
  block until it is `v` and the load again; the loop's last read finds `v` -/
  | spinUntil (q v : Nat)
  /-- test only: block, reading no word, until `n` threads wait at `q` -/
  | queued (q n : Nat)
  /-- C++20's `atomic::wait(x)` on the word at `q`: the queue's wait in a loop, which returns once
  a wait ends as not equal, and waits again after one ends woken or left -/
  | cxxWait (q x : Nat)

/-- A thread's control: its operations left, its register, and a wait between its two steps (its
pointer, whether it is timed). -/
structure Ctl where
  ops : List Op
  r : Nat := 0
  pend : Option (Nat × Bool) := none

/-- WebAssembly's code of a wait's end. -/
def code : WaitEnd → Nat
  | .woken => 0
  | .notEqual => 1
  | .left => 2

/-- Go on at `c`, or finish with the register once nothing is left to run: a thread's last
operation and its end are one move. -/
def goOn (c : Ctl) : Next St Mem Ctl Nat :=
  if c.ops.isEmpty && c.pend.isNone then .done c.r else .cont c

/-- **One step of thread `i`** under parameters `pr` and queue operations `Q`: the pending wait's
second step, or the next operation. -/
def step (pr : QueueParams) (Q : QueueOps Err St Nat Mem Nat Nat) (i : Tid) (c : Ctl) :
    M (Next St Mem Ctl Nat) :=
  let ret (c' : Ctl) (e : WaitEnd) : M (Next St Mem Ctl Nat) :=
    pure (goOn { c' with pend := none, r := code e })
  match c.pend with
  | some (q, tm) => WaitQueue.resume Q pr i q tm c (ret c)
  | none =>
    match c.ops with
    | [] => pure (.done c.r)
    | op :: ops =>
      let c' := { c with ops }
      match op with
      | .wait q x tm =>
        WaitQueue.wait Q pr i 32 q .seqCst (BitVec.ofNat 32 x) tm { c' with pend := some (q, tm) }
          (ret c')
      | .notify q n? => do
        let n ← WaitQueue.notify Q pr q n?
        pure (goOn { c' with r := n })
      | .store q v => do
        let _ ← A.acc (.store 32 q (BitVec.ofNat 32 v) (some .seqCst))
        pure (goOn c')
      | .spinUntil q v => do
        let w ← A.int 32 (← A.acc (.load 32 q .seqCst))
        if w.toNat = v then pure (goOn c')
        else pure (.block (.cond (fun m => m.words q == v) c))
      | .queued q n => do
        let p : Mem → Bool := fun m => decide (n ≤ (m.qs.waiters q).length)
        if p (← get).mem then pure (goOn c') else pure (.block (.cond p c'))
      | .cxxWait q x =>
        WaitQueue.wait Q pr i 32 q .seqCst (BitVec.ofNat 32 x) false
          { c with pend := some (q, false) } (ret c')

/-- The program for WebAssembly's queue. -/
def progO : Prog St Mem Err Nat Ctl Nat Unit := { L, step := step .ordered Qo }

/-- The program for the futex's and C++20's queue. -/
def progL : Prog St Mem Err Nat Ctl Nat Unit := { L, step := step .loose Ql }

/-- The program under `pm`, with `Qm`. -/
def progM : Prog St Mem Err Nat Ctl Nat Unit := { L, step := step pm Qm }

/-- The id of the `j`-th thread of a start: the main thread, then its first children. -/
def startId (j : Nat) : Tid := if j = 0 then .root else Tid.root.child (j - 1)

/-- Threads started at the given operations, on the start's memory. -/
def start (codes : List (List Op)) : Cfg St Mem Nat Ctl Nat :=
  { mem := mem0, thr := codes.mapIdx fun j ops =>
      { id := startId j, st := { mem := mem0 }, status := .run { ops },
        kids := if j = 0 then codes.length - 1 else 0 } }

/-- The zero oracle at every thread: a notify in any order takes the oldest waiters first. -/
def orc : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- Thread `j`'s first internal choice answers `1`, the others' zero: its first notify in any
order takes the second waiter. -/
def orc1 (j : Nat) : POrc :=
  ⟨fun t => if t = startId j then Orc.ofList [1] [] else Orc.zero, fun _ => 0⟩

/-- An interleaving's outcome: the threads' results (`none` for a thread not finished: blocked for
good, faulted, or out of fuel), the fault if any, whether the fuel ran out with a thread still
able to move, and the final shared memory. -/
structure Out where
  rs : List (Option Nat)
  fault : Option (Fault Err)
  outOfFuel : Bool
  mem : Mem

/-- **Every outcome of every interleaving** of program `p` at pool oracle `po`, within `fuel`
moves. -/
def explore (p : Prog St Mem Err Nat Ctl Nat Unit) (po : POrc) (fuel : Nat)
    (k : Cfg St Mem Nat Ctl Nat) : List Out :=
  match fuel, k.readyList with
  | _, [] => [out k none false]
  | 0, _ => [out k none true]
  | n + 1, rs => rs.flatMap fun i =>
    match move p po k i with
    | some (.ret _ (.ok (), k')) => explore p po n k'
    | some (.ret _ (.error f, k')) => [out k' (some f) false]
    | _ => [out k none false]
where
  res (th : Thr St Mem Nat Ctl Nat) : Option Nat :=
    match th.status with
    | .done r => some r
    | _ => none
  out (k : Cfg St Mem Nat Ctl Nat) (f : Option (Fault Err)) (b : Bool) : Out :=
    ⟨k.thr.map res, f, b, k.mem⟩

/-- Every thread finished, no fault, the fuel not run out. -/
def Out.ok (o : Out) : Bool := o.rs.all Option.isSome && o.fault.isNone && !o.outOfFuel

/-! ## WebAssembly: `QueueParams.ordered`

The word waited on is at `0`, a flag at `1`. -/

/-- A waiter, a thread that stores another value and notifies, then sets the flag, and a thread
that waits for the flag and notifies. -/
def lost : List (List Op) :=
  [[.wait 0 0 false], [.store 0 1, .notify 0 (some 1), .store 1 1],
    [.spinUntil 1 1, .notify 0 (some 1)]]

-- A wait's read and its enqueue are one step: every interleaving ends with every thread done, the
-- waiter woken by the first notify or finding the new value, never woken by the second notify
-- after the first found no waiter (the lost wake-up a read split from its enqueue would admit).
#guard
  let os := explore progO orc 20 (start lost)
  os.all (fun o => o.ok && (o.rs == [some 0, some 1, some 0] || o.rs == [some 1, some 0, some 0]))
    && os.any (·.rs == [some 0, some 1, some 0]) && os.any (·.rs == [some 1, some 0, some 0])
    && !os.any (·.rs == [some 0, some 0, some 1])

/-- Two waiters at `0`, the second once the first waits, and a notify of one once both wait. -/
def oldest : List (List Op) :=
  [[.wait 0 0 false], [.queued 0 1, .wait 0 0 false], [.queued 0 2, .notify 0 (some 1)]]

-- Oldest first: every interleaving wakes the first waiter; the second blocks for good.
#guard (explore progO orc 20 (start oldest)).all fun o =>
  o.rs == [some 0, none, some 1] && o.fault.isNone && !o.outOfFuel

-- A second notify of one wakes the second waiter: every thread done.
#guard (explore progO orc 20
    (start [[.wait 0 0 false], [.queued 0 1, .wait 0 0 false],
      [.queued 0 2, .notify 0 (some 1), .notify 0 (some 1)]])).all fun o =>
  o.ok && o.rs == [some 0, some 0, some 1]

/-- Two waiters at `0` and a notify asking for `n?` once both wait. -/
def two (n? : Option Nat) : List (List Op) :=
  [[.wait 0 0 false], [.queued 0 1, .wait 0 0 false], [.queued 0 2, .notify 0 n?]]

-- The count: a notify asking for `5` wakes both and returns `2`, the queue left empty; so does a
-- notify with no count; a notify with no waiter returns `0`.
#guard (explore progO orc 20 (start (two (some 5)))).all fun o =>
  o.ok && o.rs == [some 0, some 0, some 2] && o.mem.qs.waiters 0 == [] && o.mem.qs.woken == []
#guard (explore progO orc 20 (start (two none))).all fun o =>
  o.ok && o.rs == [some 0, some 0, some 2] && o.mem.qs.waiters 0 == []
#guard (explore progO orc 5 (start [[.notify 0 (some 1)]])).all fun o => o.ok && o.rs == [some 0]
#guard (explore progO orc 5 (start [[.notify 0 none]])).all fun o => o.ok && o.rs == [some 0]

-- Another value: a wait expecting `7` on a zero word returns `1`, nothing queued; its read sits
-- between two ghost updates (`syncOnMismatch`).
#guard (explore progO orc 5 (start [[.wait 0 7 false]])).all fun o =>
  o.ok && o.rs == [some 1] && o.mem.log == [.rmw 1000, .read 0, .rmw 1000] &&
    o.mem.qs.waiters 0 == []

-- A timeout: a timed wait alone returns `2`; an untimed one never finishes (blocked for good, its
-- thread queued).
#guard (explore progO orc 10 (start [[.wait 0 0 true]])).all fun o =>
  o.ok && o.rs == [some 2] && o.mem.qs.waiters 0 == []
#guard (explore progO orc 10 (start [[.wait 0 0 false]])).all fun o =>
  o.rs == [none] && !o.outOfFuel && o.mem.qs.waiters 0 == [Tid.root]

-- A timed wait and a notify: every interleaving ends with both done, the waiter woken and counted,
-- or timed out and not counted; both occur.
#guard
  let os := explore progO orc 10 (start [[.wait 0 0 true], [.notify 0 (some 1)]])
  os.all (fun o => o.ok && (o.rs == [some 0, some 1] || o.rs == [some 2, some 0]))
    && os.any (·.rs == [some 0, some 1]) && os.any (·.rs == [some 2, some 0])

-- The ghost updates: a timed wait alone logs the bracketed read, then its leave's; a notify alone
-- logs one; a wait that finds another value logs its bracketed read too.
#guard (explore progO orc 10 (start [[.wait 0 0 true]])).all fun o =>
  !o.outOfFuel && o.mem.log == [.rmw 1000, .read 0, .rmw 1000, .rmw 1000]
#guard (explore progO orc 5 (start [[.notify 0 (some 1)]])).all fun o =>
  !o.outOfFuel && o.mem.log == [.rmw 1000]

-- Without `syncOnMismatch` (`pm`, `Qm`): the enqueueing wait's read is bracketed as before, and a
-- wait that finds another value makes no ghost update, its read alone.
#guard (explore progM orc 10 (start [[.wait 0 0 true]])).all fun o =>
  !o.outOfFuel && o.mem.log == [.rmw 1000, .read 0, .rmw 1000, .rmw 1000]
#guard (explore progM orc 5 (start [[.wait 0 7 false]])).all fun o =>
  o.ok && o.rs == [some 1] && o.mem.log == [.read 0]

/-! ## The futex and C++20: `QueueParams.loose` -/

-- Any order: with the zero oracle, some interleaving wakes the first waiter and the second leaves;
-- with the notifier's oracle answering `1`, some interleaving wakes the second waiter and the first
-- leaves. Oldest first never does the second.
#guard (explore progL orc 20 (start oldest)).any (·.rs == [some 0, some 2, some 1])
#guard (explore progL (orc1 2) 20 (start oldest)).any (·.rs == [some 2, some 0, some 1])
#guard (explore progO (orc1 2) 20 (start oldest)).all fun o =>
  !o.outOfFuel && o.rs == [some 0, none, some 1]
    && !(o.rs[0]? == some (some 2) && o.rs[1]? == some (some 0))

/-- As `oldest`, the notifier then waiting until one waiter is left: it finishes only if the
first waiter was still queued after the notify, so its wake-up of the second was the oracle's
choice, not the first waiter's leaving. -/
def oldestStill : List (List Op) :=
  [[.wait 0 0 false], [.queued 0 1, .wait 0 0 false],
    [.queued 0 2, .notify 0 (some 1), .queued 0 1]]

-- The oracle chooses: with the first waiter still queued, the zero oracle never wakes the second,
-- the oracle answering `1` does.
#guard
  let os := explore progL orc 20 (start oldestStill)
  os.all (!·.outOfFuel) && !os.any (·.rs == [some 2, some 0, some 1])
#guard (explore progL (orc1 2) 20 (start oldestStill)).any (·.rs == [some 2, some 0, some 1])

-- Spurious wake-ups: an untimed wait alone returns `2`.
#guard (explore progL orc 10 (start [[.wait 0 0 false]])).all fun o => o.ok && o.rs == [some 2]

-- No ghost update: no run of the loose program logs one.
#guard (explore progL orc 20 (start oldest)).all fun o =>
  !o.outOfFuel && !o.mem.log.any Ent.isGhost
#guard (explore progL (orc1 2) 20 (start oldest)).all fun o =>
  !o.outOfFuel && !o.mem.log.any Ent.isGhost

-- C++20's wait loop and `notify_one`. A spurious wake-up sends the loop round again, so an
-- interleaving in which the waiter keeps looping before the other thread moves never ends: these
-- two checks explore a prefix only, on purpose, and read the interleavings the fuel cuts as they
-- stood. Every interleaving that ends within the fuel ends with both threads done, some ends
-- within it, and none, cut or not, makes a ghost update.
#guard
  let os := explore progL orc 18 (start [[.cxxWait 0 0], [.store 0 1, .notify 0 (some 1)]])
  os.all (fun o => o.outOfFuel || o.ok) && os.any (·.ok) && !os.any (·.mem.log.any Ent.isGhost)

-- `notify_all`: two threads in the loop, a store and a notify of every waiter: likewise, a prefix.
#guard
  let os := explore progL orc 12
    (start [[.cxxWait 0 0], [.cxxWait 0 0], [.store 0 1, .notify 0 none]])
  os.all (fun o => o.outOfFuel || o.ok) && os.any (·.ok)

-- By `Qo_sync`, a wait's first step on `Qo` runs as the bracketed read, then the entry into the
-- queue when it finds the expected value and the return otherwise.
example (pr : QueueParams) (i : Tid) (q x : Nat) (tm : Bool) (c : Ctl)
    (ret : WaitEnd → M (Next St Mem Ctl Nat)) (orc : Orc) (s : St) :=
  WaitQueue.wait_run_sync (pr := pr) (ret := ret) Qo_sync i 32 q .seqCst (BitVec.ofNat 32 x) tm c
    orc s

-- By `Qm_sync`, a wait's first step on `Qm` runs as the bracketed read and the entry into the
-- queue when it finds the expected value, and as the plain load and the return otherwise.
example (pr : QueueParams) (i : Tid) (q x : Nat) (tm : Bool) (c : Ctl)
    (ret : WaitEnd → M (Next St Mem Ctl Nat)) (orc : Orc) (s : St) :=
  WaitQueue.wait_run_sync (pr := pr) (ret := ret) Qm_sync i 32 q .seqCst (BitVec.ofNat 32 x) tm c
    orc s

end FVM.Tests.SyncObjects.Queue
