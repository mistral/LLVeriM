import FVM.Libraries.Concurrency.Pool.Run
import FVM.Tests.Core.Memory.Toy

/-!
# A toy language over a memory with one state, for the pool's tests

A test-support module. The shared memory is the memory layer's toy instance
(`FVM.Tests.Core.Memory.Toy`, a lawful `MemModel`): one memory state that every access reads and
writes at once, so every access sees the latest write of any thread. A thread's control is a
program (`Ins` list), a program counter and registers; its language state is the memory itself
(`Lens.self`). One instruction is one pool step:

- `st x v`: store `v` at cell `x` of block 0; `ld r x`: load cell `x` of block 0 into register `r`;
- `out r`: emit register `r` as the thread's own event;
- `wait x`: spin until cell `x` of block 0 is not zero (one load per step, no event);
- `spawn r code`: start a thread running `code`, the code of its id (`Tid.enc`) into register `r`;
  `async r code`: the same with a spawn that orders nothing (`DropKind.unsync`);
- `join r t`: wait for the thread whose id's code is in register `t` (`Tid.dec`), its result into
  register `r`;
- `detach t`: detach the thread whose id's code is in register `t`; `detachSelf`: detach the
  thread itself;
- past the last instruction the thread finishes with the result `enc`, register 0 times 10 plus
  register 1.

`progB` is the same language with a blocking `wait`: a load that reads zero blocks the thread
until the cell is not zero (`Wait.cond`), then retries the load, the shape of a lock's retried
read-modify-write.

`start` makes a configuration of threads at the given programs: the first is the main thread
(`root`), the others its first children, as if it had spawned them (`[0]`, `[1]`, …), so that the
ids form a spawn tree (`Cfg.IdsOk`). `explore` enumerates every interleaving: from a
configuration, every ready thread's move, to a bound on the number of moves. It reports the
interleavings the bound cuts, a thread still able to move once it is reached, as a count beside the
outcomes of those that ended (`Runs`), rather than dropping them, and a check over every
interleaving (`Runs.all`) fails when one was cut: its bound has to let every interleaving end.
-/

namespace FVM.Tests.Concurrency.Pool.Toy

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy

/-- The toy's instructions. -/
inductive Ins where
  | st (x v : Nat)
  | ld (r x : Nat)
  | out (r : Nat)
  | wait (x : Nat)
  | spawn (r : Nat) (code : List Ins)
  | async (r : Nat) (code : List Ins)
  | join (r t : Nat)
  | detach (t : Nat)
  | detachSelf

/-- A thread's control: its program, its program counter, its registers. -/
structure Ctl where
  code : List Ins
  pc : Nat := 0
  regs : List Nat := [0, 0, 0, 0]

/-- The control after the current instruction, with register `r` set to `v`. -/
def Ctl.next (c : Ctl) : Ctl := { c with pc := c.pc + 1 }

/-- Set register `r`. -/
def Ctl.set (c : Ctl) (r v : Nat) : Ctl := { c with regs := c.regs.set r v }

/-- Read register `r`. -/
def Ctl.get (c : Ctl) (r : Nat) : Nat := c.regs.getD r 0

/-- A finished thread's result. -/
def Ctl.enc (c : Ctl) : Nat := c.get 0 * 10 + c.get 1

/-- The memory accesses, through the identity lens. -/
abbrev acc {β : Type} (o : TOp β) : SemM TErr TM Nat β := memOp (Lens.self TM) id o

/-- One instruction: one pool step. -/
def step (i : Tid) (c : Ctl) : SemM TErr TM Nat (Next TM TM Ctl Nat) :=
  match c.code[c.pc]? with
  | none => pure (.done c.enc)
  | some (.st x v) => do acc (.store (0, x) v); pure (.cont c.next)
  | some (.ld r x) => do let v ← acc (.load (0, x)); pure (.cont (c.next.set r v))
  | some (.out r) => do SemM.emit (c.get r); pure (.cont c.next)
  | some (.wait x) => do
      let v ← acc (.load (0, x))
      pure (.cont (if v = 0 then c else c.next))
  | some (.spawn r code) => do
      let s ← get
      pure (.spawn { code } s fun n => c.next.set r n.enc)
  | some (.async r code) => do
      let s ← get
      pure (.spawn { code } s (fun n => c.next.set r n.enc) .unsync)
  | some (.join r t) => pure (.block (.join (Tid.dec (c.get t)) fun v => c.next.set r v))
  | some (.detach t) => pure (.block (.detach (Tid.dec (c.get t)) c.next))
  | some .detachSelf => pure (.block (.detach i c.next))

/-- The toy program for the pool, with no memory events. -/
def prog : Prog TM TM TErr Nat Ctl Nat Unit := { L := Lens.self TM, step }

/-- The step with a blocking `wait x`: a load of zero blocks until cell `x` of block 0 is not zero,
and resumes at the same instruction, which loads again. -/
def stepB (i : Tid) (c : Ctl) : SemM TErr TM Nat (Next TM TM Ctl Nat) :=
  match c.code[c.pc]? with
  | some (.wait x) => do
      let v ← acc (.load (0, x))
      pure (if v = 0 then .block (.cond (fun m => m.data 0 x != 0) c) else .cont c.next)
  | _ => step i c

/-- The toy program with a blocking `wait`. -/
def progB : Prog TM TM TErr Nat Ctl Nat Unit := { L := Lens.self TM, step := stepB }

/-- A memory with block 0 of four zero cells. -/
def mem₀ : TM := ⟨fun b => if b = 0 then some 4 else none, fun _ _ => 0, 1, 1⟩

/-- The id of the `j`-th thread of a start: the main thread, then its first children. -/
def startId (j : Nat) : Tid := if j = 0 then .root else Tid.root.child (j - 1)

/-- A configuration of threads started at the given programs: the main thread at the first, which
counts the others as its first children. -/
def start (codes : List (List Ins)) : Cfg TM TM Nat Ctl Nat :=
  { mem := mem₀, thr := codes.mapIdx fun j code =>
      { id := startId j, st := mem₀, status := .run { code },
        kids := if j = 0 then codes.length - 1 else 0 } }

/-- The all-zero pool oracle with a schedule given by a list (then `0`). -/
def orc (sch : List Nat) : POrc := ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩

/-- **The interleavings an exploration found**: the outcome of each one that ended (`ended`), and
the number of those it cut before their end (`cut`), at a thread still able to move once the
moves allowed were made, or at a move that did not return. -/
structure Runs (α : Type) where
  ended : List α
  cut : Nat
  deriving DecidableEq

/-- The interleavings of several branches, together. -/
def Runs.join {α : Type} (rs : List (Runs α)) : Runs α :=
  ⟨rs.flatMap (·.ended), (rs.map (·.cut)).sum⟩

/-- **Every interleaving ended, none cut**, with an outcome that passes `p`. -/
def Runs.all {α : Type} (r : Runs α) (p : α → Bool) : Bool := r.cut == 0 && r.ended.all p

/-- Every interleaving within `fuel` moves: the outcome of each one that ended, the threads'
statuses as results (`none` for a thread not finished) and the faulting thread, if any; and the
number of those that `fuel` moves did not bring to their end. -/
def explore (fuel : Nat) (k : Cfg TM TM Nat Ctl Nat)
    (pr : Prog TM TM TErr Nat Ctl Nat Unit := prog) : Runs (List (Option Nat) × Option Tid) :=
  match fuel, k.readyList with
  | _, [] => ⟨[(k.thr.map results, none)], 0⟩
  | 0, _ => ⟨[], 1⟩
  | n + 1, rs => Runs.join <| rs.map fun i =>
    match move pr (orc []) k i with
    | some (.ret _ (.ok (), k')) => explore n k' pr
    | some (.ret _ (.error _, k')) => ⟨[(k'.thr.map results, some i)], 0⟩
    | _ => ⟨[], 1⟩
where
  results (th : Thr TM TM Nat Ctl Nat) : Option Nat :=
    match th.status with
    | .done r => some r
    | _ => none

/-- The outcome of a scheduler-driven run of at most `fuel` steps: the threads' results when the
pool stopped, `none` otherwise. -/
def runOut (fuel : Nat) (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat)
    (pr : Prog TM TM TErr Nat Ctl Nat Unit := prog) : Option (List (Option Nat)) :=
  match runN pr (orc sch) fuel (0, k) with
  | .ret _ (.inr (.ok (), k')) => some (k'.thr.map explore.results)
  | _ => none

/-- The outcome of the unbounded run: the threads' results, `none` if it does not stop with
every thread able to answer. -/
def runAll (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat) : Option (List (Option Nat)) :=
  match run prog (orc sch) k with
  | .ret _ (.ok (), k') => some (k'.thr.map explore.results)
  | _ => none

/-- The trace of the unbounded run, if it halts. -/
def runAllTrace (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat) : List (Ev Nat Unit) :=
  match run prog (orc sch) k with
  | .ret l _ => l
  | .div _ => []

/-- The trace of a scheduler-driven run of at most `fuel` steps. -/
def runTrace (fuel : Nat) (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat) : List (Ev Nat Unit) :=
  match runN prog (orc sch) fuel (0, k) with
  | .ret l _ => l
  | .div _ => []

/-- Every list of length `n` over `0, …, a - 1`. -/
def schedules (a : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (schedules a n).flatMap fun s => (List.range a).map (· :: s)

end FVM.Tests.Concurrency.Pool.Toy
