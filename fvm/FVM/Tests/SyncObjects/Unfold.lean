import FVM.Libraries.SyncObjects.Unfold

/-!
# The unfold set in use (`FVM/Libraries/SyncObjects/Unfold.lean`)

A language proves a property of its thread step by `sync_unfold` and its walk, listing
none of the library's definitions, with rules of its own only for its own instance's operations.
This test does so on a small instance whose state holds, beside the shared words and the condition
variables' queues, the thread's registers, which no protocol step touches: every step of a blocking
call keeps them (`run_regs`), and so does a signal (`signal_regs`), whose notify reaches the
recursive `WaitQueue.pick` through the instance of `WaitQueue.pick_closed` at the property
(`pick_regs`).

It guards the set: a protocol definition a step runs that is missing from it leaves `semwalk` a goal
it cannot decompose, and a proof here fails. It also runs the form a language whose queue
operations depend on the step uses (`Qk (keys s)`): the keys rewritten before `sync_unfold`, the
walk splits the queue test of `Cond.blocked` and `Cond.clashCounter`, whose condition mentions the
queue (`step_regs`).
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Unfold

open FVM FVM.Concurrency

/-- The instance's errors. -/
inductive Err where
  /-- undefined behaviour -/
  | ub (why : String)
  /-- outside the model -/
  | unsupported (what : String)

/-- The instance's undefined behaviour and cases outside the model. -/
instance : SyncErr Err where
  ub := .ub
  unsupported := .unsupported

/-- A thread's state: the shared words and queues, the thread's registers, its oracle counters. -/
structure St where
  /-- a word at each address -/
  words : Nat → Nat
  /-- the condition variables' queues, keyed by address -/
  qs : QueueState Nat
  /-- the thread's registers, which the protocols never touch -/
  regs : Nat → Nat
  /-- the thread's oracle counters -/
  ticks : Ticks

/-- The oracle counters of a state. -/
instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- The instance's computations. -/
abbrev M := SemM Err St Unit

/-- Write `x` at `q`. -/
def wr (q x : Nat) : M Unit :=
  modify fun s => { s with words := fun a => if a = q then x else s.words a }

/-- One access, at the word at its pointer, whatever its width: the value read and whether it
wrote. -/
def acc : Access Nat → M (Nat × Bool)
  | .cas _ q x y _ _ => do
    let v := (← get).words q
    if v = x.toNat then
      wr q y.toNat
      return (v, true)
    else return (v, false)
  | .rmw op w q x _ => do
    let v := (← get).words q
    let n : BitVec w := match op with
      | .xchg => x
      | .add => BitVec.ofNat w v + x
      | .sub => BitVec.ofNat w v - x
    wr q n.toNat
    return (v, true)
  | .load _ q _ => do return ((← get).words q, true)
  | .store _ q x _ => do
    wr q x.toNat
    return (0, true)

/-- **The instance's operations**: its accesses, a thread's owner code its id's, no registry and
POSIX's default mutexes (the defaults). -/
def A : SyncOps Err St Unit St Nat (Nat × Bool) where
  acc := acc
  int w v := pure (BitVec.ofNat w v.1)
  casRes w v := pure (BitVec.ofNat w v.1, v.2)
  wordAt _ m q := some (m.words q)
  tag q := pure (BitVec.ofNat 64 q)
  owner t := t.enc

/-- **The instance's queue operations**: keyed by address, read and replaced in the state, with no
ghost update. -/
def Q : QueueOps Err St Unit St Nat Nat where
  key := id
  get := do return (← get).qs
  set qs := modify fun s => { s with qs }
  stateAt m := m.qs
  ghost _ := pure ()
  load := QueueOps.loadOf A.toAtomics

/-- The instance's atomic operations, by the coercion from `SyncOps`, which fires where the type is
written out. -/
example : Atomics Err St Unit St Nat (Nat × Bool) := A

/-- The wait queue's read through the coercion, the type written out at the argument. -/
example :
    QueueOps.loadOf (A : Atomics Err St Unit St Nat (Nat × Bool)) = QueueOps.loadOf A.toAtomics :=
  rfl

/-- The fields beside an object's first word, at the next addresses; `EBUSY` `16`. -/
def Lay : Layout Nat :=
  { claim := (· + 1), waiters := (· + 1), bound := (· + 2), users := (· + 1),
    owner := (· + 10), holders := (· + 11), ebusy := 16, marked := (· + 5) }

/-! ## The language's rules about its own instance -/

/-- An access keeps the registers. -/
@[semwalk] theorem acc_regs (a : Access Nat) : Fixes St.regs (A.acc a) := by
  show Fixes St.regs (acc a)
  cases a <;> simp only [acc, wr] <;> semwalk (disch := rfl)

/-- Reading an integer keeps the registers. -/
@[semwalk] theorem int_regs (w : Nat) (v : Nat × Bool) : Fixes St.regs (A.int w v) :=
  Fixes.pure' _

/-- Reading a compare-exchange keeps the registers. -/
@[semwalk] theorem casRes_regs (w : Nat) (v : Nat × Bool) : Fixes St.regs (A.casRes w v) :=
  Fixes.pure' _

/-- An object's name keeps the registers. -/
@[semwalk] theorem tag_regs (q : Nat) : Fixes St.regs (A.tag q) := Fixes.pure' _

/-- A note keeps the registers. -/
@[semwalk] theorem note_regs (name : String) (n : Note) (k : ObjKind) (q : Nat) :
    Fixes St.regs (A.note name n k q) := Fixes.pure' _

/-- A mutex's kind keeps the registers. -/
@[semwalk] theorem mutexKind_regs (q : Nat) : Fixes St.regs (A.mutexKind q) := Fixes.pure' _

/-- Reading the queues keeps the registers. -/
@[semwalk] theorem get_regs : Fixes St.regs Q.get := Fixes.get'.bind fun _ => Fixes.pure' _

/-- Replacing the queues keeps the registers. -/
@[semwalk] theorem set_regs (qs : QueueState Nat) : Fixes St.regs (Q.set qs) :=
  Fixes.modify' fun _ => rfl

/-- A ghost update keeps the registers. -/
@[semwalk] theorem ghost_regs (k : Nat) : Fixes St.regs (Q.ghost k) := Fixes.pure' _

/-- **The waiters in the oracle's order keep the registers**: `WaitQueue.pick_closed` at the
property, the choice moving only the counters. -/
@[semwalk] theorem pick_regs : ∀ (n : Nat) (l : List Tid),
    Fixes St.regs (WaitQueue.pick n l : M (List Tid)) :=
  WaitQueue.pick_closed (Φ := fun _ x => Fixes St.regs x) (Fixes.choose' fun _ => rfl)

/-! ## Every step, with no library definition named -/

/-- **Every step of a blocking call keeps the registers**, when the caller's return does. -/
theorem run_regs {σ' C R : Type} (i : Tid) (k : SyncStep Nat → C)
    (ret : BitVec 32 → M (Next σ' St C R)) (hr : ∀ v, Fixes St.regs (ret v)) (s : SyncStep Nat) :
    Fixes St.regs (SyncStep.run A Q Lay i k ret s) := by
  cases s <;> sync_unfold <;> semwalk (disch := first | rfl | exact hr _)

/-- **A signal keeps the registers**, when the caller's return does: its notify orders the waiters
by `pick_regs`. -/
theorem signal_regs {σ' C R : Type} (c : Nat) (n? : Option Nat)
    (ret : BitVec 32 → M (Next σ' St C R)) (hr : ∀ v, Fixes St.regs (ret v)) :
    Fixes St.regs (Cond.signal A Q "pthread_cond_signal" c n? ret) := by
  sync_unfold; semwalk (disch := first | rfl | exact hr _)

/-! ## Queue operations keyed by the step

A language may build its queue operations from the step, keyed by the condition variables whose
queue the step changes (`Qk (keys s)`). It rewrites the keys before `sync_unfold`, not inside it
(`sync_unfold [keys]`): there, the rewrite reaches the condition of the queue test in
`Cond.blocked` and `Cond.clashCounter`, which mentions the queue (`Q.key c`), but not the
condition's `Decidable` instance, and `split` fails on that `if`. -/

/-- The condition variables whose queue a step changes (`SyncStep.queue?`), as a list of keys. -/
def keys : SyncStep Nat → List Nat
  | .condUnlock c _ _ | .condWake c _ => [c]
  | _ => []

/-- **Queue operations for the keys `ks`**: keyed by address, read in the state; a replacement of
the queues changes only the waiters of the keys `ks` lists. -/
def Qk (ks : List Nat) : QueueOps Err St Unit St Nat Nat where
  key := id
  get := do return (← get).qs
  set qs := modify fun s =>
    { s with qs := { qs with waiters := fun k => if k ∈ ks then qs.waiters k else s.qs.waiters k } }
  stateAt m := m.qs
  ghost _ := pure ()
  load := QueueOps.loadOf A.toAtomics

/-- **A step of a blocking call with the queue operations keyed by the step.** -/
def step {σ' C R : Type} (i : Tid) (k : SyncStep Nat → C) (ret : BitVec 32 → M (Next σ' St C R))
    (s : SyncStep Nat) : M (Next σ' St C R) :=
  SyncStep.run A (Qk (keys s)) Lay i k ret s

/-- Reading the keyed queues keeps the registers. -/
@[semwalk] theorem getk_regs (ks : List Nat) : Fixes St.regs (Qk ks).get :=
  Fixes.get'.bind fun _ => Fixes.pure' _

/-- Replacing the keyed queues keeps the registers. -/
@[semwalk] theorem setk_regs (ks : List Nat) (qs : QueueState Nat) :
    Fixes St.regs ((Qk ks).set qs) :=
  Fixes.modify' fun _ => rfl

/-- A ghost update of the keyed queues keeps the registers. -/
@[semwalk] theorem ghostk_regs (ks : List Nat) (k : Nat) : Fixes St.regs ((Qk ks).ghost k) :=
  Fixes.pure' _

/-- **Every step keeps the registers with the queue keyed by the step**, when the caller's return
does: the keys rewritten first (`simp only [keys]`), then `sync_unfold`; the walk splits the queue
test of `Cond.blocked` (`.condBlocked`) and `Cond.clashCounter` (`.condClashCounter`). -/
theorem step_regs {σ' C R : Type} (i : Tid) (k : SyncStep Nat → C)
    (ret : BitVec 32 → M (Next σ' St C R)) (hr : ∀ v, Fixes St.regs (ret v)) (s : SyncStep Nat) :
    Fixes St.regs (step i k ret s) := by
  cases s <;> unfold step <;> simp only [keys] <;> sync_unfold <;>
    semwalk (disch := first | rfl | exact hr _)

end FVM.Tests.SyncObjects.Unfold
