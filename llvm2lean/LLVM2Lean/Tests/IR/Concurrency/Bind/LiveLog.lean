import LLVM2Lean.Tests.IR.Concurrency.Bind.Guess
import LLVM2Lean.Tests.IR.Concurrency.Bind.Live

/-!
# The guessing heap's liveness and `nofree` events, judged (heap note §1–§2.6)

The guessing heap logs the events the graph's judgements read (`Bind/Guess.lean`): an allocation's
marker, the end and lifetime bytes' writes and reads, a heap allocation's acquiring reads of the end
bytes of the blocks it reuses, and a `nofree` activation's entry and exit. Here they are judged as
`Bind/Live.lean`'s tests judge hand-made logs (`addrOkB`: LLVM's default model with the test
happens-before `syncHb`).

* **Heap reuse** (`reuseRun`): one thread allocates a heap block, frees it, and allocates another at
  the same address. With the reused block drawn (`reuseOrc`), the second allocation reads the
  first's end byte with acquire before its marker, and address reuse is accepted; with nothing drawn
  it reads nothing, and the heap clause rejects the run.
* **`nofree`'s events** (`nofreeSrc`): `main` allocates a heap block, starts a worker that frees it
  and then sets a flag, and calls `@g`, `nofree`, which reads the flag. Under both schedules `@g`'s
  entry and exit are logged once each, with one code, the exit with the verdict "kept" drawn at the
  oracle's zero; without `nofree` nothing is logged. The verdict's judgement (`llvmNofreeOk`) is
  tested on hand-made logs (`LLVM2Lean/Tests/IR/Concurrency/Bind/Live.lean`, `nfSync`, `nfNoSync`): on these
  runs' logs its happens-before search takes the interpreter too long.
* **Stack ends** (`exitLive`): a frame's pop writes its blocks' lifetime bytes dead and no end
  byte; `pthread_exit`, after its pops, writes the end bytes of the thread's stack gone, its free.
* **Lifetime markers** (`Guess.lifetimeRace`): `llvm.lifetime.start` writes the lifetime byte alive,
  `llvm.lifetime.end` writes it dead, after reading both liveness bytes.
* **A read-modify-write reads the log's liveness as a read** (`gRmw`), as `Mem.rmw` does: a `cmpxchg`
  on an object outside its lifetime compares poison, `unsupported`, and an `atomicrmw` there writes,
  UB (`deadRmw`); a `tail` callee's `cmpxchg` on its caller's `alloca` is UB when it fails (a read of
  an `alloca` LLVM reads the call as not accessing, `Mem.tailAllocaMsg`) and when it writes, as
  `Mem.rmwHidden` answers (`tailRmw`).
* **Another thread's access to a frame a `tail` call hides** (`hiddenOther`): the frame is torn
  down for the other threads, so a store, an `atomicrmw` and a copy into it are UB. Where LLVM
  exploits the hide (an `alloca` of a frame hidden by a call without a `byval` argument,
  `recHiddenNMR`), a load, a `cmpxchg` and a copy out of it are UB too, as the callee's own load
  (`Mem.tailAllocaMsg`; `corpus/llvm-readings/c72-tail-thread.ll`); elsewhere a load, or a copy out
  of it, is `unsupported` (the callee's frame may reuse its addresses: `hiddenOtherByval`). The access's own UB comes first: a misaligned load, a store to an object
  outside its lifetime, and a copy whose destination is such an object while its source is
  hidden.
* **A `tail` call of a declaration** (`tailDecl`, `tailDeclMalloc`, `tailDeclByval`, `tailDeclLater`):
  a declaration pushes no frame, so the guessing heap would log no hide; there the step that starts
  such a call (`pthread_create`, `pthread_join`, `malloc`) from a frame with an `alloca` or a
  `byval` parameter while another thread may run is `unsupported` (`tailDeclWhy`). Without `tail`,
  from a frame without either, or on the main thread before its first `pthread_create` to a
  declaration that starts no thread, the run goes on. The whole memory judges the hidden frame
  itself (`runMemK`): the other thread's load and store are UB, and nothing is refused, before a
  spawn or after.
* **An access of no byte reads the log's liveness** (`freeOther`, `hiddenOther`, `deadRmw`): a
  `load` or `store` of `{}` or `[0 x i32]` through a block another thread freed, or into another
  thread's hidden frame, is UB through the freed block, as at `Mem` (`Mem.zeroUB`), and defined
  into the hidden frame: it reads and writes nothing, so no pass can act on it; a store of no byte to a dead object is UB; a
  load of no byte
  from a dead object is `unsupported` as a sized one is (`deadReadMsg`); a misaligned one is UB; a
  copy or a `memset` of no byte checks nothing.
* **Heap reuse across threads** (`reuseSrc`): `main` frees a heap block and a worker allocates one at
  the same address, the oracle drawing the reuse; each thread's plain store and load of its own block
  race with nothing, since race locations are keyed by block and the two blocks' ids differ (and the
  worker's allocation acquires the free). A shared global accessed the same way races (`sharedSrc`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.LiveLog

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc exitNofreeOwn)
open LLVM2Lean.Tests.IR.Concurrency.LogHeap (describeEnd)
open LLVM2Lean.Tests.IR.Concurrency.Bind.Live (addrOkB)
open LLVM2Lean.Tests.IR.Concurrency.Bind.Guess (lifetimeRace toLogLog marksOf isHeapBlk)

/-! ## Heap reuse -/

/-- One thread's heap requests: a block of 16 bytes at `addr`, freed, then another at `addr`. -/
def reuseProg (addr : Nat) : MG (GMem pickSC) (Ptr × Ptr) := do
  let p ← LHeap.access Who.main (.malloc .malloc 16 16 true addr)
  LHeap.access Who.main (.free .malloc (.val p))
  let q ← LHeap.access Who.main (.malloc .malloc 16 16 true addr)
  return (p, q)

/-- `reuseProg 65536` at the internal oracle `int`: the two blocks, and the log as the pool's
events of the main thread. -/
def reuseRun (int : Nat → Nat) : Option ((Ptr × Ptr) × List (Ev Event BAcc)) :=
  match (reuseProg 65536).run { int, env := fun _ => 0 }
      ({ mem := GMem.empty pickSC false } : StG (GMem pickSC)) with
  | .ret _ (.ok pq, s) => some (pq, tagAccs Tid.root (s.mem.log.flatMap BOp.accs))
  | _ => none

/-- The first block (the same at every oracle: its address is the request's). -/
def firstBlk : BlockId := ((reuseRun fun _ => 0).map (·.1.1.blk)).getD 0

/-- **The oracle that draws the reuse**: at the second allocation's draws (counters `4` and `5`,
after the first allocation's draw and marker and the `free`'s read and write), one block, the
first. -/
def reuseOrc (n : Nat) : Nat := if n < 4 then 0 else if n = 4 then 1 else firstBlk

/-- Whether the accesses read the end byte of `b` with acquire. -/
def acqEnd (L : List (Ev Event BAcc)) (b : BlockId) : Bool :=
  L.any fun e => match e.2 with
    | .mem (.read c _ a) => c == (b, recBase + 1) && a.1.md == .atom .acquire .system
    | _ => false

-- The two blocks share an address, as heap blocks of one family.
#guard match reuseRun reuseOrc with
  | some ((p, q), _) => p.blk ≠ q.blk && reuses p.blk q.blk
  | none => false
-- With the reuse drawn, the second allocation acquires the first's end, and reuse is accepted.
#guard match reuseRun reuseOrc with
  | some (_, L) => acqEnd L firstBlk && addrOkB L
  | none => false
-- With nothing drawn, it reads nothing, and the heap clause rejects the run.
#guard match reuseRun fun _ => 0 with
  | some (_, L) => !acqEnd L firstBlk && !addrOkB L
  | none => false

/-! ## `nofree` through synchronisation -/

/-- `main` allocates a heap block, starts a worker that frees it and sets `@flag`, and calls `@g`,
which reads `@flag`. -/
def nofreeSrc : String := "
@flag = global i32 0, align 4

declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define internal ptr @worker(ptr %p) {
entry:
  call void @free(ptr %p)
  store atomic i32 1, ptr @flag monotonic, align 4
  ret ptr null
}

define internal i32 @g() {
entry:
  %v = load atomic i32, ptr @flag monotonic, align 4
  ret i32 %v
}

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %p = call ptr @malloc(i64 8)
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %p)
  %v = call i32 @g()
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}
"

/-- `m` with `@g` `nofree` when `nf`. -/
def withNofree (nf : Bool) (m : Module) : Module :=
  { m with funcs := m.funcs.map fun fn =>
      if fn.name == "g" then { fn with attrs := { fn.attrs with nofree := nf } } else fn }

/-- Run `main` of `src`, changed by `f`, over the guessing heap with `pickSC` under `sched`: its end
and its events. -/
def runEvs (src : String) (f : Module → Module) (sched : Nat → Nat) :
    String × List (Ev Event BAcc) :=
  match (do
    let m ← elaborateText src
    m.wf
    let some fi := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, fi) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", [])
  | .ok (m, fi) =>
    let m := f m
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc sched)
        (gThreadsInit pickSC (entrySetup m fi [])) with
    | .ret l (r, _) => (describeEnd r, l)
    | .div _ => ("diverges", [])

/-- The entries and the exits (with their verdicts) among the events. -/
def actsOf (L : List (Ev Event BAcc)) : List (Nat × Option Bool) :=
  L.filterMap fun e => match e.2 with
    | .mem (.fence a) =>
      match entryOfLoc a.1.md a.1.acc, exitOfLoc a.1.md a.1.acc with
      | some c, _ => some (c, none)
      | _, some (c, v) => some (c, some v)
      | _, _ => none
    | _ => none

/-- The two schedules: `main` first, the worker first. -/
def scheds : List (Nat → Nat) := [fun _ => 0, fun _ => 1]

-- Both runs end; `@g`'s entry and exit are logged once each, the exit with the verdict "kept".
#guard scheds.all fun sc => (runEvs nofreeSrc (withNofree true) sc).1 == "exit 0"
#guard scheds.all fun sc =>
  actsOf (runEvs nofreeSrc (withNofree true) sc).2 == [(0, none), (0, some false)]
-- Without `nofree`, no activation is logged.
#guard scheds.all fun sc => actsOf (runEvs nofreeSrc (withNofree false) sc).2 == []

/-! ## A thread's exit ends its `byval` copies -/

/-- Among the events, in order, the end writes of `byval` copies (`true`) and the `nofree` exits
(`false`). -/
def copyEndsAndExits (L : List (Ev Event BAcc)) : List Bool :=
  L.filterMap fun e => match e.2 with
    | .mem (.write c v _) =>
      if c.2 = recBase + 1 ∧ v ≠ recLive ∧ (BlockId.fixed c.1).copy then some true else none
    | .mem (.fence a) => if (exitOfLoc a.1.md a.1.acc).isSome then some false else none
    | _ => none

-- The worker, `nofree`, makes a `byval` copy for `@leave`, which calls `pthread_exit`
-- (`LLVM2Lean/Tests/IR/Concurrency/Thread.lean`, `exitNofreeOwn`): the copy's end is written gone once,
-- by the end of the thread's stack after its pops (the pops' end of the copy writes its lifetime
-- byte, no free), before the worker's exit, whose verdict sees it.
#guard scheds.all fun sc =>
  (runEvs exitNofreeOwn id sc).1 == "exit 0"
#guard scheds.all fun sc =>
  copyEndsAndExits (runEvs exitNofreeOwn id sc).2 == [true, false]

/-- A worker calls `@f`, whose `alloca` is alive when `@f` calls `pthread_exit`; `main` joins it. -/
def exitLive : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)

define void @f() {
entry:
  %x = alloca i32, align 4
  store i32 1, ptr %x, align 4
  call void @pthread_exit(ptr null)
  unreachable
}

define internal ptr @worker(ptr %a) {
entry:
  call void @f()
  ret ptr null
}

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}
"

/-- Whether block `b` is a stack block, decoded from its id. -/
def isStackBlk (b : BlockId) : Bool := match b.fixed.kind with
  | .stack => true
  | _ => false

/-- Among the events, in order, the writes that end a stack block: `false` for its lifetime byte
written dead, `true` for its end byte written gone. -/
def stackEnds (L : List (Ev Event BAcc)) : List Bool :=
  L.filterMap fun e => match e.2 with
    | .mem (.write c v _) =>
      if isStackBlk c.1 ∧ v ≠ recLive then
        if c.2 = recBase then some false else if c.2 = recBase + 1 then some true else none
      else none
    | _ => none

-- The worker's `pthread_exit` pops `@f`'s frame, which writes `%x`'s lifetime byte dead, as every
-- stack end but the thread's (no free), then ends the thread's stack, which writes its end byte
-- gone (POSIX: the end of its storage, a free for the `nofree` judgements, `freedOf`); `main`'s
-- return pops its frame, which writes `%t`'s lifetime byte dead. Under both schedules the run ends.
#guard scheds.all fun sc =>
  (runEvs exitLive id sc).1 == "exit 0" &&
    stackEnds (runEvs exitLive id sc).2 == [false, true, false]

/-! ## Lifetime markers -/

/-- The writes of lifetime bytes among the events: whether each writes alive. -/
def lifeWrites (L : List (Ev Event BAcc)) : List Bool :=
  L.filterMap fun e => match e.2 with
    | .mem (.write c v _) => if c.2 = recBase then some (decide (v = recLive)) else none
    | _ => none

-- `main`'s `alloca` is made alive, then dead.
#guard lifeWrites (runEvs lifetimeRace id fun _ => 0).2 == [true, false]

/-! ## A read-modify-write and an access to a hidden frame, read from the log -/

/-- Run `main` of `src` over the guessing heap with `pickSC`, under `sched` and the threads' oracles
`orc`: its end, an error with its kind and message. -/
def runK (src : String) (sched : Nat → Nat := fun _ => 0) (orc : Tid → Orc := fun _ => Orc.zero) :
    String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) { thr := orc, sched }
        (gThreadsInit pickSC (entrySetup m f [])) with
    | .ret _ (r, _) =>
      match r with
      | .error (_, .err (.ub w)) => s!"ub {w}"
      | .error (_, .err (.unsupported w)) => s!"unsupported {w}"
      | _ => describeEnd r
    | .div _ => "diverges"

/-- `main` ends its `alloca`'s lifetime, then runs `op` on it (`LLVM2Lean/Tests/IR/Sem/Pairs/cmpxchg_dead.ub.ll`
over the guessing heap). -/
def deadRmw (op : String) (ended : Bool := true) : String := s!"
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)

define i32 @main() \{
entry:
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 5, ptr %a, align 4
  {if ended then "call void @llvm.lifetime.end.p0(ptr %a)" else ""}
  {op}
  ret i32 0
}
"

-- The value read is poison: a `cmpxchg` compares it, `unsupported`; an `atomicrmw` writes, UB. Read
-- as a write, the `cmpxchg` was UB too. The object alive, both run.
#guard runK (deadRmw "%r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4") ==
  "unsupported cmpxchg: a comparison with a poison value"
#guard runK (deadRmw "%r = atomicrmw add ptr %a, i32 1 seq_cst, align 4") ==
  "ub store to a stack object outside its lifetime"
#guard runK (deadRmw "%r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4" false) == "stop"
#guard runK (deadRmw "%r = atomicrmw add ptr %a, i32 1 seq_cst, align 4" false) == "stop"

/-- `main` passes its `alloca`, holding `3`, to a `tail` callee (`tail` when `tl`), which runs
`cmpxchg` against `cmp` (`LLVM2Lean/Tests/IR/Sem/Pairs/tail_hidden.ub.ll` with a read-modify-write). -/
def tailRmw (cmp : Nat) (tl : Bool := true) : String := s!"
define void @f(ptr %p) \{
entry:
  %r = cmpxchg ptr %p, i32 {cmp}, i32 7 seq_cst seq_cst, align 4
  ret void
}

define i32 @main() \{
entry:
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  {if tl then "tail " else ""}call void @f(ptr %a)
  ret i32 0
}
"

-- A failing `cmpxchg` on the caller's hidden `alloca` is a load there, UB: LLVM reads the `tail` call,
-- which passes no `byval` argument, as not accessing it (`Mem.tailAllocaMsg`, the thread's mark
-- `GThread.nmr`); one that succeeds writes, UB (`Mem.rmwHidden`). Without `tail`, both run.
#guard runK (tailRmw 5) == s!"ub {Mem.tailAllocaMsg}"
#guard runK (tailRmw 3) == "ub store to a caller's stack during a tail call"
#guard runK (tailRmw 5 false) == "stop"
#guard runK (tailRmw 3 false) == "stop"

/-- `main` publishes `%b`, outside its lifetime, in `@pb`, starts a worker with `%a`, holding `3`, and
calls `@g` (`tail` when `tl`), which waits until the worker has run `access` (`%p` is `%a`, `%q` is
`%b`). -/
def hiddenOther (access : String) (tl : Bool := true) : String := s!"
@ready = global i32 0, align 4
@done = global i32 0, align 4
@pb = global ptr null, align 8
@sink = global i32 0, align 4

define internal ptr @worker(ptr %p) \{
entry:
  %q = load ptr, ptr @pb, align 8
  br label %wait
wait:
  %r = load atomic i32, ptr @ready acquire, align 4
  %z = icmp eq i32 %r, 0
  br i1 %z, label %wait, label %go
go:
  {access}
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}

define internal void @g() \{
entry:
  store atomic i32 1, ptr @ready release, align 4
  br label %wait
wait:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %wait, label %out
out:
  ret void
}

define i32 @main() \{
entry:
  %t = alloca i64, align 8
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %b)
  store i32 3, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %b)
  store ptr %b, ptr @pb, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %a)
  {if tl then "tail " else ""}call void @g()
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

/-- The answer to another thread's access to a hidden frame. -/
def hiddenOtherAns : String := s!"unsupported {hiddenOtherMsg}"

/-- The answer to another thread's read of a frame whose hide LLVM exploits. -/
def hiddenReadAns : String := s!"ub {Mem.tailAllocaMsg}"

/-- `hiddenOther` with `@g` taking a `byval` copy of `%a`: LLVM does not read that `tail` call as not
accessing the caller's `alloca`s (`Mem.BlockMeta.noModRef`). -/
def hiddenOtherByval (access : String) : String :=
  ((hiddenOther access).replace "define internal void @g() {"
    "define internal void @g(ptr byval(i32) align 4 %bv) {").replace
    "tail call void @g()" "tail call void @g(ptr byval(i32) align 4 %a)"

/-- The answer to another thread's write into a hidden frame. -/
def hiddenStoreAns : String := "ub store to a caller's stack during a tail call"

-- The worker reads `main`'s hidden frame, or copies out of it: UB, LLVM reads the `tail` call as not
-- accessing the frame's `alloca`s ([242], `c72`); a dead object's read too. It writes, updates or
-- copies into it: UB, the frame torn down for it. Without `tail`, the run ends.
#guard runK (hiddenOther "%v = load i32, ptr %p, align 4") (fun n => n) == hiddenReadAns
#guard runK (hiddenOther "store i32 4, ptr %p, align 4") (fun n => n) == hiddenStoreAns
#guard runK (hiddenOther "%v = atomicrmw add ptr %p, i32 1 seq_cst, align 4") (fun n => n) ==
  hiddenStoreAns
#guard runK (hiddenOther "%v = cmpxchg ptr %p, i32 3, i32 9 seq_cst seq_cst, align 4")
  (fun n => n) == hiddenReadAns
#guard runK (hiddenOther "%v = load i32, ptr %q, align 4") (fun n => n) == hiddenReadAns
#guard runK (hiddenOther "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %q, i64 4, i1 false)")
  (fun n => n) == hiddenStoreAns
#guard runK (hiddenOther "call void @llvm.memcpy.p0.p0.i64(ptr @sink, ptr %p, i64 4, i1 false)")
  (fun n => n) == hiddenReadAns
-- A `tail` call with a `byval` argument: LLVM does not exploit the hide, so the read, a `cmpxchg`
-- and a copy out of the frame stay `unsupported`, the `cmpxchg` comparing poison; a store stays UB.
#guard runK (hiddenOtherByval "%v = load i32, ptr %p, align 4") (fun n => n) == hiddenOtherAns
#guard runK (hiddenOtherByval "%v = cmpxchg ptr %p, i32 3, i32 9 seq_cst seq_cst, align 4")
  (fun n => n) == "unsupported cmpxchg: a comparison with a poison value"
#guard runK (hiddenOtherByval "call void @llvm.memcpy.p0.p0.i64(ptr @sink, ptr %p, i64 4, i1 false)")
  (fun n => n) == hiddenOtherAns
#guard runK (hiddenOtherByval "store i32 4, ptr %p, align 4") (fun n => n) == hiddenStoreAns
#guard runK (hiddenOther "%v = load i32, ptr %p, align 4" false) (fun n => n) == "exit 0"
#guard runK (hiddenOther "store i32 4, ptr %p, align 4" false) (fun n => n) == "exit 0"
-- The access's own UB comes first: a misaligned load, a store to `%b` (outside its lifetime), a copy
-- from the hidden `%a` to `%b` (its destination checked before the hide answers).
#guard runK (hiddenOther "%p1 = getelementptr i8, ptr %p, i64 1
  %v = load i16, ptr %p1, align 2") (fun n => n) == "ub misaligned access"
#guard runK (hiddenOther "store i32 4, ptr %q, align 4") (fun n => n) ==
  "ub store to a stack object outside its lifetime"
#guard runK (hiddenOther "call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 4, i1 false)")
  (fun n => n) == "ub store to a stack object outside its lifetime"

/-! ## A `tail` call of a declaration in a module that spawns -/

/-- `@f` stores `42` into its `alloca` `%a`, then starts `@reader` on it and joins it, both calls
`tail` when `tl` (`corpus/llvm-readings/c98-tail-decl-thread.ll`); `@reader` runs `access` on `%a`
(`%p`) and copies `@cell` into `@out`, which `@f` returns. With `glob`, `@f` holds no `alloca`: the
reader gets `@cell`, and `access` must not name `%a`. -/
def tailDecl (access : String) (tl : Bool := true) (glob : Bool := false) : String :=
  let t := if tl then "tail " else ""
  s!"
@tid = global i64 0
@out = global i32 0
@cell = global i32 42

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define ptr @reader(ptr %p) \{
  {access}
  %w = load i32, ptr @cell
  store i32 %w, ptr @out
  ret ptr null
}

define i32 @f() \{
  {if glob then "" else "%a = alloca i32
  store i32 42, ptr %a"}
  %c = {t}call i32 @pthread_create(ptr @tid, ptr null, ptr @reader, ptr {if glob then "@cell" else "%a"})
  %id = load i64, ptr @tid
  %j = {t}call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out
  ret i32 %v
}

define i32 @main() \{
  %r = call i32 @f()
  ret i32 %r
}
"

/-- The answer to a `tail` call of a declaration from a frame with stack objects. -/
def tailDeclAns : String := s!"unsupported {tailDeclWhy}"

-- The reader loads or stores `@f`'s `alloca` while `@f`'s `tail` call of `pthread_create`, then of
-- `pthread_join`, hides it: UB at `Mem` (DSE deletes the store, `c98`), but the guessing heap logs
-- no hide for a declaration, so the step that starts the call is `unsupported` (`tailDeclWhy`),
-- under each schedule. Without `tail` both runs end; so does one whose `@f` holds no stack object,
-- with `tail`.
#guard runK (tailDecl "%v = load i32, ptr %p, align 4") == tailDeclAns
#guard runK (tailDecl "%v = load i32, ptr %p, align 4") (fun n => n) == tailDeclAns
#guard runK (tailDecl "store i32 4, ptr %p, align 4") (fun n => n) == tailDeclAns
#guard runK (tailDecl "%v = load i32, ptr %p, align 4" false) == "exit 42"
#guard runK (tailDecl "store i32 4, ptr %p, align 4" false) (fun n => n) == "exit 42"
#guard runK (tailDecl "%v = load i32, ptr %p, align 4" true true) (fun n => n) == "exit 42"

/-- Run `main` of `src` over the whole memory (`tprogG` at `Mem`) under `sched`: its end, an error
with its kind and message. -/
def runMemK (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := Mem) {} m) (porc sched) (threadsInit (entrySetup m f [])) with
    | .ret _ (r, _) =>
      match r with
      | .error (_, .err (.ub w)) => s!"ub {w}"
      | .error (_, .err (.unsupported w)) => s!"unsupported {w}"
      | _ => describeEnd r
    | .div _ => "diverges"

/-- In a module that spawns, `main` holds an `alloca` and calls `malloc`, `tail` when `tl`, before
it starts any thread. -/
def tailDeclMalloc (tl : Bool) : String := s!"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)

define i32 @main() \{
  %t = alloca i64, align 8
  %b = {if tl then "tail " else ""}call ptr @malloc(i64 4)
  ret i32 0
}
"

/-- In a module that spawns, `@g`, which holds no `alloca` but a `byval` parameter, calls `malloc`,
`tail` when `tl`; `main` passes it a copy of its `%a`. -/
def tailDeclByval (tl : Bool) : String := s!"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)

define internal i32 @g(ptr byval(i32) align 4 %bv) \{
  %b = {if tl then "tail " else ""}call ptr @malloc(i64 4)
  ret i32 0
}

define i32 @main() \{
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  ret i32 %r
}
"

-- The whole memory judges the hidden frame itself: on `c98`'s shape the reader's load is UB, LLVM
-- reading the call as not accessing the `alloca` (`Mem.tailAllocaMsg`), and its store is UB, the
-- frame torn down; without `tail` the run ends. No step over it notes `tailDeclWhy`.
#guard runMemK (tailDecl "%v = load i32, ptr %p, align 4") == s!"ub {Mem.tailAllocaMsg}"
#guard runMemK (tailDecl "%v = load i32, ptr %p, align 4") (fun n => n) == s!"ub {Mem.tailAllocaMsg}"
#guard runMemK (tailDecl "store i32 4, ptr %p, align 4") (fun n => n) == hiddenStoreAns
#guard runMemK (tailDecl "%v = load i32, ptr %p, align 4" false) == "exit 42"
-- Before its first `pthread_create` the main thread is the only thread, and `malloc` starts none:
-- its `tail` call goes on over the guessing heap, from a frame with an `alloca` or from one with
-- only a `byval` parameter (`hideByval`); so do the calls without `tail`, and the whole memory's.
#guard runK (tailDeclMalloc true) == "exit 0"
#guard runK (tailDeclMalloc false) == "exit 0"
#guard runMemK (tailDeclMalloc true) == "exit 0"
#guard runK (tailDeclByval true) == "exit 0"
#guard runK (tailDeclByval false) == "exit 0"
#guard runMemK (tailDeclByval true) == "exit 0"

/-- `main`, with `alloca`s `%t` (the thread id) and `%a`, calls `malloc` with `tail`, starts a worker
that stores `7` in `@out`, runs `late`, joins the worker (`tail` when `tj`) and returns `@out`.
`@g`, which holds no `alloca` but a `byval` parameter, and `@h`, which holds neither, call
`malloc` with `tail`. -/
def tailDeclLater (late : String) (tj : Bool := false) : String := s!"
@out = global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)

define ptr @worker(ptr %p) \{
  store i32 7, ptr @out
  ret ptr null
}

define internal i32 @g(ptr byval(i32) align 4 %bv) \{
  %b = tail call ptr @malloc(i64 4)
  ret i32 0
}

define internal i32 @h() \{
  %b = tail call ptr @malloc(i64 4)
  ret i32 0
}

define i32 @main() \{
  %t = alloca i64, align 8
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %b0 = tail call ptr @malloc(i64 4)
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  {late}
  %id = load i64, ptr %t, align 8
  %j = {if tj then "tail " else ""}call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out
  ret i32 %v
}
"

-- Over the guessing heap: before its first `pthread_create` the main thread is the only thread,
-- and `malloc` starts none, so its `tail` call goes on. After it, a `tail` call of `pthread_join`,
-- of `malloc`, or of `malloc` from `@g`, whose frame holds only its `byval` copy, is refused;
-- without `tail`, or from `@h`, whose frame holds nothing, the run ends. The whole memory refuses
-- none of them.
#guard runK (tailDeclLater "") == "exit 7"
#guard runK (tailDeclLater "" true) == tailDeclAns
#guard runK (tailDeclLater "%b1 = tail call ptr @malloc(i64 4)") == tailDeclAns
#guard runK (tailDeclLater "%b1 = call ptr @malloc(i64 4)") == "exit 7"
#guard runK (tailDeclLater "%r = call i32 @g(ptr byval(i32) align 4 %a)") == tailDeclAns
#guard runK (tailDeclLater "%r = call i32 @h()") == "exit 7"
#guard runMemK (tailDeclLater "" true) == "exit 7"
#guard runMemK (tailDeclLater "%b1 = tail call ptr @malloc(i64 4)") == "exit 7"
#guard runMemK (tailDeclLater "%r = call i32 @g(ptr byval(i32) align 4 %a)") == "exit 7"

/-! ## An access of no byte reads the log's liveness -/

/-- A worker frees `main`'s heap block `%p`; `main` joins it, then runs `access` (`%p1` is one byte
past `%p`). -/
def freeOther (access : String) : String := s!"
define internal ptr @worker(ptr %p) \{
entry:
  call void @free(ptr %p)
  ret ptr null
}

define i32 @main() \{
entry:
  %t = alloca i64, align 8
  %p = call ptr @malloc(i64 8)
  %p1 = getelementptr i8, ptr %p, i64 1
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %p)
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  {access}
  ret i32 0
}

declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
"

-- A load or store of no byte through a block another thread freed is UB, as at `Mem` on one
-- thread (`Tests/IR/Memory/ZeroSize.lean`, llubi's reading, `Mem.zeroUB`): the log's liveness
-- holds the other thread's free. Into another thread's frame a `tail` call hides, it is defined. A sized load is UB, and so is a
-- misaligned access of no byte (the record check comes first). A copy or a `memset` of no byte
-- checks nothing.
#guard runK (freeOther "%v = load i32, ptr %p, align 4") == "ub use after free"
#guard runK (freeOther "%v = load {}, ptr %p, align 4") == "ub use after free"
#guard runK (freeOther "store {} zeroinitializer, ptr %p, align 4") == "ub use after free"
#guard runK (freeOther "%v = load [0 x i32], ptr %p, align 4") == "ub use after free"
#guard runK (freeOther "%v = load {}, ptr %p1, align 4") == "ub misaligned access"
#guard runK (freeOther "call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, i1 false)") ==
  "exit 0"
#guard runK (freeOther "call void @llvm.memcpy.p0.p0.i64(ptr %p1, ptr %p, i64 0, i1 false)") ==
  "exit 0"
#guard runK (freeOther "") == "exit 0"
#guard runK (hiddenOther "%v = load {}, ptr %p, align 4") (fun n => n) == "exit 0"
#guard runK (hiddenOther "store {} zeroinitializer, ptr %p, align 4") (fun n => n) == "exit 0"
#guard runK (hiddenOther "%v = load {}, ptr %p, align 4" false) (fun n => n) == "exit 0"
-- A load of no byte from a dead object is `unsupported`, as a sized one is here: at `Mem` it is
-- refused when an alive block has taken the object's addresses (`Mem.reusedRead`), which a step
-- cannot see (`deadReadMsg`). A store of no byte there is UB on the thread's own records
-- (`Mem.zeroUB`).
#guard runK (deadRmw "%v = load {}, ptr %a, align 4") == s!"unsupported {deadReadMsg}"
#guard runK (deadRmw "store {} zeroinitializer, ptr %a, align 4") ==
  "ub store to a stack object outside its lifetime"
#guard runK (deadRmw "%v = load {}, ptr %a, align 4" false) == "stop"

/-! ## Heap reuse across threads races with nothing -/

/-- A worker allocates an 8-byte heap block, stores to it, loads it and frees it; `main` does the
same after starting it, then joins. -/
def reuseSrc : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define internal ptr @worker(ptr %a) {
entry:
  %q = call ptr @malloc(i64 8)
  store i64 2, ptr %q, align 8
  %v = load i64, ptr %q, align 8
  call void @free(ptr %q)
  ret ptr null
}

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %p = call ptr @malloc(i64 8)
  store i64 1, ptr %p, align 8
  %v = load i64, ptr %p, align 8
  call void @free(ptr %p)
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}
"

/-- Run `main` of `src` over the guessing heap with `pickSC`, `main` first until it waits, under the
threads' oracles `orc`: its end and its events. -/
def runO (src : String) (orc : Tid → Orc) : String × List (Ev Event BAcc) :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", [])
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) { thr := orc, sched := fun _ => 0 }
        (gThreadsInit pickSC (entrySetup m f [])) with
    | .ret l (r, _) => (describeEnd r, l)
    | .div _ => ("diverges", [])

/-- The heap blocks marked among the events, with the thread that made each. -/
def heapMarks (L : List (Ev Event BAcc)) : List (Tid × BlockId) :=
  L.filterMap fun e => match e.2 with
    | .mem (.fence a) =>
      (markOfLoc a.1.md a.1.acc).bind fun b => if isHeapBlk b then some (e.1, b) else none
    | _ => none

/-- `main`'s heap block (the same at every oracle of the worker: `main` runs first). -/
def mainBlk : BlockId :=
  (((heapMarks (runO reuseSrc fun _ => Orc.zero).2).find? (·.1 == Tid.root)).map (·.2)).getD 0

/-- **The worker's oracle that draws the reuse**: its `malloc`'s address at its counter `2` (after
the draws of its window entry mark and of `allocOk`), `main`'s block's; then one reused block,
`main`'s. -/
def reuseOrcW : Tid → Orc := fun t =>
  if t = [0] then
    ⟨fun n => if n = 2 then mainBlk.fixed.addr.toNat else if n = 3 then 1
      else if n = 4 then mainBlk else 0, fun _ => 0⟩
  else Orc.zero

-- The run ends; the two blocks share an address and differ; the worker's allocation acquires
-- `main`'s block's end; and no byte pair races.
#guard (runO reuseSrc reuseOrcW).1 == "exit 0"
#guard match heapMarks (runO reuseSrc reuseOrcW).2 with
  | [(t, b), (t', b')] => t == Tid.root && t' == [0] && b == mainBlk && b' != b &&
      b'.fixed.addr == b.fixed.addr
  | _ => false
#guard acqEnd (runO reuseSrc reuseOrcW).2 mainBlk
#guard (scRaces (toLogLog (runO reuseSrc reuseOrcW).2)).length == 0

/-- The control: the two threads store to and load one global instead. -/
def sharedSrc : String :=
  ((reuseSrc.replace "  %q = call ptr @malloc(i64 8)\n" "").replace "ptr %q" "ptr @g"
    |>.replace "  %p = call ptr @malloc(i64 8)\n" "" |>.replace "ptr %p" "ptr @g"
    |>.replace "  call void @free(ptr @g)\n" "") ++ "@g = global i64 0, align 8\n"

-- The same accesses on one block race.
#guard (runO sharedSrc fun _ => Orc.zero).1 == "exit 0"
#guard 0 < (scRaces (toLogLog (runO sharedSrc fun _ => Orc.zero).2)).length


end LLVM2Lean.Tests.IR.Concurrency.Bind.LiveLog
