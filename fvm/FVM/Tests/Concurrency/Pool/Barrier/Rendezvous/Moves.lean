import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of the pool's rendezvous moves

A toy language whose threads create a rendezvous, spawn, join, meet and quit, each instruction one
pool step; at a meeting a thread brings one number and keeps the sum of what the meeting gathered
(the language's function of every participant's value). Every interleaving is explored
(`explore`), and `allEnd` checks that none was cut; the programs of four threads run under a few
schedulers instead (`runSched`), their interleavings being too many. The main thread is `root`; the rendezvous it
creates first is its child `0`, and the threads it spawns after are its children `1`, `2`, `3`.

* two threads exchange: each ends with the sum of both payloads, in every interleaving;
* four threads exchange alike;
* two disjoint member lists in one rendezvous, the four threads interleaved: each pair sums its own;
* a member that quits before or while the other waits releases it, with its own payload alone;
  with exit order, the same program faults against it (`BarFail.exit`) in every interleaving,
  while a quit of a thread that the meeting does not list is no fault in any;
* an arrival outside its own member list faults (`BarFail.notMember`);
* at a rendezvous that is not strict, two member lists sharing a thread leave a deadlock, a stop
  with no fault; at a strict one, a fault (`BarFail.diverge`, or `BarFail.stuck`);
* at a strict rendezvous, two member lists that share only a thread that has quit, its quit
  ordered before every arrival: no clash in any interleaving; with the quit not ordered first, some
  interleaving clashes;
* a rendezvous event is a barrier or rendezvous event (`PoolEv.isBarOrRdv`).
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Rendezvous.Moves

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (mem₀ orc Runs)

/-- The toy's instructions, with rendezvous. -/
inductive RIns where
  /-- create a rendezvous, strict or not, keeping exit order or not, its id into register `r` -/
  | rnew (r : Nat) (strict exitOrd : Bool)
  /-- spawn a thread running `code`, its id into register `r` -/
  | spawn (r : Nat) (code : List RIns)
  /-- join the thread whose id is in register `t`, its result into register `r` -/
  | join (r t : Nat)
  /-- meet at the rendezvous of register `b` with member list `ms`, bringing `v`; the sum of
  what the meeting gathered into register `dst` -/
  | meet (b : Nat) (ms : List Tid) (v dst : Nat)
  /-- quit the rendezvous of register `b` -/
  | quit (b : Nat)

/-- A thread's control: its program, its program counter, its registers. -/
structure RCtl where
  /-- the program -/
  code : List RIns
  /-- the program counter -/
  pc : Nat := 0
  /-- the registers; the result of a thread is its register `3` -/
  regs : List Nat := List.replicate 8 0

/-- The next instruction. -/
def RCtl.next (c : RCtl) : RCtl := { c with pc := c.pc + 1 }
/-- Set register `r`. -/
def RCtl.set (c : RCtl) (r v : Nat) : RCtl := { c with regs := c.regs.set r v }
/-- Read register `r`. -/
def RCtl.get (c : RCtl) (r : Nat) : Nat := c.regs.getD r 0

/-- One instruction: one pool step. -/
def rstep (_ : Tid) (c : RCtl) : SemM TErr TM Nat (Next TM TM RCtl Nat) :=
  match c.code[c.pc]? with
  | none => pure (.done (c.get 3))
  | some (.rnew r s eo) =>
    pure (.block (.bar (.rdv (.new s (fun b => c.next.set r b.enc) eo))))
  | some (.spawn r code) => do
      let s ← get
      pure (.spawn { code, regs := c.regs } s fun n => c.next.set r n.enc)
  | some (.join r t) => pure (.block (.join (Tid.dec (c.get t)) fun v => c.next.set r v))
  | some (.meet b ms v dst) =>
    pure (.block (.bar (.rdv (.meet (Tid.dec (c.get b)) [] ms [v] .unsync
      fun g => c.next.set dst (g.map fun p => p.2.headD 0).sum))))
  | some (.quit b) => pure (.block (.bar (.rdv (.quit (Tid.dec (c.get b)) .unsync c.next))))

/-- The toy program with rendezvous. -/
def rprog : Prog TM TM TErr Nat RCtl Nat Unit := { L := Lens.self TM, step := rstep }

/-- The main thread alone at `code`. -/
def rstart (code : List RIns) : Cfg TM TM Nat RCtl Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run { code } }] }

/-- Every interleaving within `fuel` moves: the threads' results (`none` for a thread not
finished) and the fault, if any, of each that ended; and how many were cut. -/
def explore (fuel : Nat) (k : Cfg TM TM Nat RCtl Nat) :
    Runs (List (Option Nat) × Option (Fault TErr)) :=
  match fuel, k.readyList with
  | _, [] => ⟨[(k.thr.map res, none)], 0⟩
  | 0, _ => ⟨[], 1⟩
  | n + 1, rs => Runs.join <| rs.map fun i =>
    match move rprog (orc []) k i with
    | some (.ret _ (.ok (), k')) => explore n k'
    | some (.ret _ (.error f, k')) => ⟨[(k'.thr.map res, some f)], 0⟩
    | _ => ⟨[], 1⟩
where
  /-- A thread's result, if it finished. -/
  res (th : Thr TM TM Nat RCtl Nat) : Option Nat :=
    match th.status with
    | .done r => some r
    | _ => none

/-- Every interleaving of `code` ends within 40 moves (none cut) as `ok` says, and there is one. -/
def allEnd (code : List RIns) (ok : List (Option Nat) × Option (Fault TErr) → Bool) : Bool :=
  let os := explore 40 (rstart code)
  !os.ended.isEmpty && os.all ok

/-- **One run of `code` under a scheduler**: at move `j` the ready thread of index `sch j` (modulo
their number) moves; the threads' results and the fault, if any, once no thread can move or within
`fuel` moves. For programs whose interleavings are too many to explore. -/
def runSched (sch : Nat → Nat) (fuel : Nat) (code : List RIns) :
    List (Option Nat) × Option (Fault TErr) :=
  go fuel 0 (rstart code)
where
  /-- The run from configuration `k` at move `j`, `n` moves left. -/
  go : Nat → Nat → Cfg TM TM Nat RCtl Nat → List (Option Nat) × Option (Fault TErr)
    | 0, _, k => (k.thr.map explore.res, none)
    | n + 1, j, k =>
      match k.readyList[sch j % k.readyList.length]? with
      | none => (k.thr.map explore.res, none)
      | some i =>
        match move rprog (orc []) k i with
        | some (.ret _ (.ok (), k')) => go n (j + 1) k'
        | some (.ret _ (.error f, k')) => (k'.thr.map explore.res, some f)
        | _ => (k.thr.map explore.res, none)

/-- Schedulers for the larger programs: always the first ready thread, always the last, and two
that mix. -/
def scheds : List (Nat → Nat) :=
  [fun _ => 0, fun _ => 7, fun j => j, fun j => (j * 5 + 3) % 11]

/-- Thread ids: the main thread and its children. -/
def m : Tid := .root
/-- The main thread's child `n`. -/
def ch (n : Nat) : Tid := Tid.root.child n

-- two threads exchange: 10 + 20 for both
#guard allEnd [.rnew 0 false false, .spawn 1 [.meet 0 [m, ch 1] 20 3], .meet 0 [m, ch 1] 10 3,
  .join 2 1] (· == ([some 30, some 30], none))
-- four threads exchange: 10 + 20 + 30 + 40 for all (under each scheduler of `scheds`)
#guard scheds.all fun sch => runSched sch 60 [.rnew 0 false false,
  .spawn 4 [.meet 0 [m, ch 1, ch 2, ch 3] 20 3],
  .spawn 5 [.meet 0 [m, ch 1, ch 2, ch 3] 30 3], .spawn 6 [.meet 0 [m, ch 1, ch 2, ch 3] 40 3],
  .meet 0 [m, ch 1, ch 2, ch 3] 10 3, .join 7 4, .join 7 5, .join 7 6] ==
  ([some 100, some 100, some 100, some 100], none)
-- two disjoint member lists in one rendezvous: each pair sums its own (under each scheduler)
#guard scheds.all fun sch => runSched sch 60 [.rnew 0 false false,
  .spawn 4 [.meet 0 [m, ch 1] 20 3], .spawn 5 [.meet 0 [ch 2, ch 3] 30 3],
  .spawn 6 [.meet 0 [ch 2, ch 3] 40 3],
  .meet 0 [m, ch 1] 10 3, .join 7 4, .join 7 5, .join 7 6] ==
  ([some 30, some 30, some 70, some 70], none)
-- a member quits first, or while the other waits: the other gets its own payload alone
#guard allEnd [.rnew 0 false false, .spawn 1 [.quit 0], .meet 0 [m, ch 1] 10 3, .join 2 1]
  (· == ([some 10, some 0], none))
-- with exit order (strict), the same program faults against it in every interleaving: a member
-- of the meeting quits
#guard allEnd [.rnew 0 true true, .spawn 1 [.quit 0], .meet 0 [m, ch 1] 10 3, .join 2 1]
  fun o => o.2 matches some (.bar _ .exit)
-- with exit order, a thread that no meeting lists quits while `m` and `ch 1` meet: no fault in
-- any interleaving, the order being per meeting
#guard allEnd [.rnew 0 true true, .spawn 5 [.meet 0 [m, ch 1] 20 3], .spawn 6 [.quit 0],
  .meet 0 [m, ch 1] 10 3] (· == ([some 30, some 30, some 0], none))
-- an arrival outside its own member list
#guard allEnd [.rnew 0 false false, .meet 0 [ch 1] 10 3]
  fun o => o.2 matches some (.bar _ .notMember)
-- two member lists sharing a thread: not strict, a deadlock with no fault
#guard allEnd [.rnew 0 false false, .spawn 1 [.meet 0 [ch 1, ch 2] 20 3],
  .spawn 2 [.meet 0 [m, ch 2] 30 3], .meet 0 [m, ch 1] 10 3]
  fun o => o.2 == none && o.1.all (· == none)
-- strict: a fault in every interleaving, at the clash or at the stuck pool
#guard allEnd [.rnew 0 true true, .spawn 1 [.meet 0 [ch 1, ch 2] 20 3],
  .spawn 2 [.meet 0 [m, ch 2] 30 3], .meet 0 [m, ch 1] 10 3]
  fun o => o.2 matches some (.bar _ .diverge) || o.2 matches some (.bar _ .stuck)
-- strict, without exit order: thread `ch 1` quits, ordered before every arrival by the main
-- thread's join; `m` and `ch 2` meet `[m, ch 2, ch 1]`, `ch 3` meets `[ch 1, ch 3]`. The lists
-- share only `ch 1`, which has quit: no clash in any interleaving, each meeting sums its own
#guard (explore 60 (rstart [.rnew 0 true false, .spawn 5 [.quit 0], .join 4 5,
    .spawn 6 [.meet 0 [m, ch 2, ch 1] 20 3], .spawn 7 [.meet 0 [ch 1, ch 3] 40 3],
    .meet 0 [m, ch 2, ch 1] 10 3])).all
  (· == ([some 30, some 0, some 30, some 40], none))
-- two lists sharing only `ch 1`, whose quit is not ordered first: where an arrival meets the
-- other list's pending one before the quit, the shared thread is still there, a clash
#guard (explore 40 (rstart [.rnew 0 true false, .spawn 5 [.quit 0],
    .spawn 6 [.meet 0 [ch 1, ch 2] 20 3], .meet 0 [m, ch 1] 10 3])).ended.any
  (·.2 matches some (.bar _ .diverge))
-- a rendezvous event is a barrier or rendezvous event (`PoolEv.isBarOrRdv`), as a barrier's is
#guard (PoolEv.rdv (E := Nat) (M := Nat) (ch 0) (.meet 0 .sync)).isBarOrRdv &&
  (PoolEv.newBar (E := Nat) (M := Nat) (ch 0)).isBarOrRdv &&
  !(PoolEv.spawn (E := Nat) (M := Nat) (ch 1) .sync).isBarOrRdv

end FVM.Tests.Concurrency.Pool.Barrier.Rendezvous.Moves
