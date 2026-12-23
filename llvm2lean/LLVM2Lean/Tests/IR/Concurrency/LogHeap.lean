import LLVM2Lean.Tests.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.LogHeap

/-!
# Tests of the logging heap and of the race judgement (`LLVM2Lean/IR/Concurrency/LogHeap.lean`)

The difftest's threaded programs (`threads/`), run in the pool over the logging heap (`tprogG` at
`LogMem`) under sampled schedules:
* `race_counter`: two unsynchronised increments of a global, racy under every schedule;
* `mutex_counter`: the same increments under a mutex, race free (the lock's `acquire`
  compare-exchange reads the unlock's `release` exchange);
* `create_join`: the child's write and the parent's read after the join, ordered by the join.

Their ends are the ones the pool over `Mem` gives (`threads.py`'s expected outcomes).
Lake does not track the `.ll` files (`include_str`): touch this file after editing one.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.LogHeap

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)

/-- How a run ended: the exit status, or another end. -/
def describeEnd (r : Except (Tid × Fault Outcome) Unit) : String :=
  match r with
  | .error (_, .err (.exit c)) => s!"exit {c.toNat}"
  | .error (i, .err _) => s!"error in {i.enc}"
  | .error (i, .join t _) => s!"join fault {i.enc} {t.enc}"
  | .error (i, .bar b _) => s!"barrier fault {i.enc} {b.enc}"
  | .ok () => "stop"

/-! The compiler specialises the thread step at `LogMem` once and charges it to the first
definition that runs there; the three definitions below take it a part each (only the compilation
is staged), so that `runLog` and each of them stay well within the heartbeat limit. -/

/-- The machine step at `LogMem`, as the main thread. -/
def logMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG LogMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `LogMem`. -/
def logSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG LogMem) : MG LogMem (TCtlG LogMem ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `LogMem`. -/
def logMachThread (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    MG LogMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` over the logging heap under `sched`, or under the pool oracle `po` (the
threads' own answers too): its end, the number of accesses logged, and the number of racing
pairs. -/
def runLog (src : String) (sched : Nat → Nat := fun _ => 0) (po : POrc := porc sched) :
    String × Nat × Nat :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", 0, 0)
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := LogMem) {} m) po
        (logThreadsInit (entrySetup m f [])) with
    | .ret l (r, _) =>
      (describeEnd r, (l.filter fun e => e.2 matches .mem _).length, (scRaces l).length)
    | .div _ => ("diverges", 0, 0)

/-- The racing pairs' locations of `src` under `sched`. -/
def raceLocs (src : String) (sched : Nat → Nat := fun _ => 0) : List (Nat × Nat) :=
  match elaborateText src with
  | .error _ => []
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => []
    | some f =>
      match Concurrency.run (tprogG (H := LogMem) {} m) (porc sched)
          (logThreadsInit (entrySetup m f [])) with
      | .ret l _ => (scRaces l).filterMap fun (_, b) => b.lab.acc?.map fun (x, _, _) => (x.off, x.size)
      | .div _ => []

/-- `race_counter` at -O0. -/
def raceO0 : String := include_str "threads/ll/race_counter.O0.ll"
/-- `race_counter` at -O2. -/
def raceO2 : String := include_str "threads/ll/race_counter.O2.ll"
/-- `mutex_counter` at -O0. -/
def mutexO0 : String := include_str "threads/ll/mutex_counter.O0.ll"
/-- `mutex_counter` at -O2. -/
def mutexO2 : String := include_str "threads/ll/mutex_counter.O2.ll"
/-- `create_join` at -O0. -/
def createJoinO0 : String := include_str "threads/ll/create_join.O0.ll"

/-- The number of racing pairs of a run. -/
def races (src : String) (sched : Nat → Nat := fun _ => 0) : Nat := (runLog src sched).2.2

-- `race_counter`: racy under main-first, child-first and alternating schedules, at -O0 and -O2.
#guard 0 < races raceO0
#guard 0 < races raceO0 (fun _ => 1)
#guard 0 < races raceO0 (fun n => n)
#guard 0 < races raceO2
#guard 0 < races raceO2 (fun _ => 1)
-- The races are on the counter: 4-byte accesses at offset 0.
#guard (raceLocs raceO0).all (· == (0, 4))

-- `mutex_counter`: no race under any of the schedules.
#guard races mutexO0 == 0
#guard races mutexO0 (fun _ => 1)  == 0
#guard races mutexO0 (fun n => n)  == 0
#guard races mutexO2 == 0
#guard races mutexO2 (fun n => n) == 0
-- The `-O2` runs reach `main`'s end: its `tail` calls of `pthread_mutex_init` and `pthread_mutex_lock`
-- are judged by the whole memory, not refused (`tailDeclWhy` is the guessing heap's), so the counts
-- above cover the threads' accesses.
#guard (runLog mutexO2).1 == "exit 0"
#guard (runLog mutexO2 (fun n => n)).1 == "exit 0"

-- `create_join`: the join orders the child's write before the parent's read.
#guard races createJoinO0 == 0

-- The ends are the pool's over `Mem` (`threads.py`): `mutex_counter` checks its counters and
-- exits 0; the racy counter ends at 1 or 2 by the schedule (2 under these, the increments being
-- one step each); accesses are logged.
#guard (runLog mutexO0).1 == "exit 0"
#guard (runLog raceO0) == ("exit 2", 12, 3)
#guard (runLog raceO0).1 == "exit 2" ∨ (runLog raceO0).1 == "exit 1"
#guard 0 < (runLog raceO0).2.1

/-! ## Only accesses of the same bytes synchronise -/

/-- Message passing: the child writes `@data`, then sets the `i32` flag with a release store;
`main` waits with an acquire load of type `ty` at the flag, then reads `@data`. -/
def mp (ty : String) : String := s!"
@data = global i32 0
@flag = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @child(ptr %arg) \{
  store i32 7, ptr @data, align 4
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}
define i32 @main() \{
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @child, ptr null)
  br label %wait
wait:
  %i = load atomic {ty}, ptr @flag acquire, align 4
  %z = icmp eq {ty} %i, 0
  br i1 %z, label %wait, label %go
go:
  %v = load i32, ptr @data, align 4
  ret i32 %v
}"

/-- The child first for 6 pool steps, then round robin: the flag is set before `main` reads it. -/
def childFirst (n : Nat) : Nat := if n < 6 then 1 else n

-- The `i32` acquire reads the `i32` release: they synchronise, no race.
#guard raceLocs (mp "i32") childFirst == []
-- An `i16` acquire of the `i32` flag does not synchronise with its release (only perfectly
-- overlapping accesses do, `LangRef c46feed:4260-4266`): the read of `@data` races with the
-- child's write, and the two flag accesses of different extents race (the pairs in the log order
-- of their later access, `hbPairs`).
#guard raceLocs (mp "i16") childFirst == [(0, 2), (0, 4)]

/-! ## An `unordered` access: UB first, then the refusal -/

/-- How a run ended, by kind: `ub`, `unsupported`, the exit status, or another end. -/
def endKind (src : String) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := LogMem) {} m) (porc fun _ => 0)
        (logThreadsInit (entrySetup m f []) m.spawns) with
    | .ret _ (.error (_, .err (.ub _)), _) => "ub"
    | .ret _ (.error (_, .err (.unsupported _)), _) => "unsupported"
    | .ret _ (r, _) => describeEnd r
    | .div _ => "diverges"

/-- A module that spawns, whose `main` makes an `unordered` load through `ptr` (after the spawn). -/
def unorderedLoad (ptr : String) : String := s!"
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @child(ptr %a) \{
  ret ptr null
}
define i32 @main() \{
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @child, ptr null)
  %v = load atomic i32, ptr {ptr} unordered, align 4
  ret i32 %v
}"

-- Through poison: UB, whatever the ordering (the refusal applies only to an access that would go
-- ahead). Through `@g`: refused.
#guard endKind (unorderedLoad "poison") == "ub"
#guard endKind (unorderedLoad "@g") == "unsupported"

/-! ## The frame law (`LHeapFrame`) of the logging heap, alone, in a launch and with the registry -/

example : LHeapFrame LogMem := inferInstance
example : LHeapFrame (Regioned LogMem) := inferInstance
example : LHeapFrame (WithReg Tid LogMem) := inferInstance

/-! ## The OS requests: the plain ones, forwarded by the launch's heap and the registry's -/

example {β : Type} (w : Who) (r : OSReq β) : LHeap.osReq (H := LogMem) w r = osReqPlain r := rfl
example {β : Type} (w : Who) (r : OSReq β) :
    LHeap.osReq (H := Regioned LogMem) w r = osReqPlain r := rfl
example {β : Type} (w : Who) (r : OSReq β) :
    LHeap.osReq (H := WithReg Tid LogMem) w r = WithReg.onBase (osReqPlain r) := rfl

end LLVM2Lean.Tests.IR.Concurrency.LogHeap
