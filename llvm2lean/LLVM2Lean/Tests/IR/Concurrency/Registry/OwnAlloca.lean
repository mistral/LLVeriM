import LLVM2Lean.Tests.IR.Concurrency.Registry.LogRun
import LLVM2Lean.IR.Concurrency.Bind.RuleRun

/-!
# `memory(...)`'s exemption at the heaps the threads share: the running thread's `alloca`s only

LangRef `memory`: "It is always valid to read and write allocas, and to read global constants,
even if `memory(none)` is used, as these effects are not externally observable"
(`LangRef c46feed:2341-2344`). The exemption (`Act.exempt`) covers the stack blocks the activation's
thread made since its mark (`HeapReg.since`). At the heaps whose block ids count every thread's
blocks, a block is made since the mark when its id is not below it, whoever made it. In a module
that spawns, the heaps that know the threads share the blocks (the heap with the registry, the
logging and poisoning heaps, with or without it) also ask, from the run's start, that the running
thread's frames own it (`HeapReg.sinceShared`, `HeapView.ownSince`; `WithReg.ownFrames`,
`LogHeap.ownFrames`), so every such heap gives the same verdict, and a call's exemption does not
change while it runs. A `byval` copy of a pending call is on the running thread's stack too, so
there its caller's exemption covers it (docs: threads and GPU launches, "A call's own allocas across
threads").

* `otherAlloca`: `main` calls `f(ptr @cell)`, `memory(argmem: readwrite)`, which tells the worker it
  entered through its argument; the worker then makes an `alloca` and publishes it through `@cell`;
  `f` reads the published pointer through its argument (an `argmem` read) and then reads the
  `alloca` through it, a pointer based on no parameter: another thread's stack block, which
  LangRef's exemption of allocas may or may not cover, so `unsupported` in `main`
  (`StG.exemptUnknown`).
  Over the heap with the registry (`RMem`), the logging heap with and without it (`WithReg Tid
  LogMem`, `LogMem`) and the poisoning heap with and without it (`RPMem`, `PMem`).
* `ownAlloca`, the control: after the spawn, `f` reads its own `alloca` and its callee's, both made
  during the call: no UB.
* The pool over the whole memory without the registry (`runThreads`), whose memory counts the
  blocks of every thread but knows no spawn, keeps the block-count test: no UB there.
* `copyRead`: `f`, `memory(none)`, passes its `alloca` by value to `g`, which reads its copy. In a
  module that does not spawn, every heap exempts the copy, made during `f`'s call: `ret 5`. In one
  that declares `pthread_create` and never calls it, every heap that knows the threads share the
  blocks exempts it too, as a copy of the running thread's pending call, noted on its stack with
  `f`'s frame (`Stack.noteCopy`, `HeapView.ownSince`): `exit 5` at the record (`RMem`) and at every
  race run alike, where the copy, owned by no frame, was once judged as memory `f` may not read.
* `copyMidSpawn`: `f`, `memory(write, inaccessiblemem: readwrite)`, passes its `alloca` by value to
  `g`, which writes its copy, makes the run's first spawn, then reads the copy back. The write is
  noted on `f`'s activation and the read finds it: `exit 5` at every heap. With an exemption that
  changed at the spawn, the write went unnoted and the read was poison (UB at `main`'s branch).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.OwnAlloca

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread LLVM2Lean.Tests.IR.Concurrency.Registry.Hb
open LLVM2Lean.Tests.IR.Concurrency.Registry.LogRun

/-- Another thread's `alloca`, made while `main`'s call to `f` runs, read by `f` through a
pointer based on no parameter. -/
def otherAlloca : String := "
@cell = global [2 x ptr] zeroinitializer
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define i32 @f(ptr %p) memory(argmem: readwrite) {
entry:
  store atomic ptr %p, ptr %p monotonic, align 8
  %s = getelementptr ptr, ptr %p, i64 1
  br label %wait
wait:
  %q = load atomic ptr, ptr %s monotonic, align 8
  %z = icmp eq ptr %q, null
  br i1 %z, label %wait, label %go
go:
  %v = load i8, ptr %q, align 1
  ret i32 7
}
define void @mk() {
entry:
  %a = alloca i8, align 1
  %s = getelementptr ptr, ptr @cell, i64 1
  store atomic ptr %a, ptr %s monotonic, align 8
  br label %spin
spin:
  %d = load atomic i32, ptr @done monotonic, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define ptr @worker(ptr %arg) {
entry:
  br label %wait
wait:
  %e = load atomic ptr, ptr @cell monotonic, align 8
  %z = icmp eq ptr %e, null
  br i1 %z, label %wait, label %go
go:
  call void @mk()
  ret ptr null
}
define i32 @main() {
  %t = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %x = call i32 @f(ptr @cell)
  store atomic i32 1, ptr @done monotonic, align 4
  %id = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %x
}"

/-- The control: after the spawn, `f` reads its own `alloca` and its callee `g` its own, both
made during `f`'s call. -/
def ownAlloca : String := "
@cell = global [2 x ptr] zeroinitializer
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define i8 @g() {
  %b = alloca i8, align 1
  store i8 2, ptr %b, align 1
  %w = load i8, ptr %b, align 1
  ret i8 %w
}
define i32 @f(ptr %p) memory(argmem: readwrite) {
  %o = alloca i8, align 1
  store i8 1, ptr %o, align 1
  %v = load i8, ptr %o, align 1
  %w = call i8 @g()
  %s = add i8 %v, %w
  %x = zext i8 %s to i32
  ret i32 %x
}
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %x = call i32 @f(ptr @cell)
  %id = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %x
}"

/-- `main` of `src`, elaborated and checked. -/
def loadMain (src : String) : Except String (Module × FnId) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  pure (m, f)

/-- The UB's message, or how the run ended otherwise. -/
def endOf {μ σ C : Type} (r : Except (Tid × Fault Outcome) Unit) (k : Cfg σ μ Event C Ret) :
    String :=
  match r with
  | .error (_, .err (.ub why)) => why
  | _ => describe (Mv := Empty) [] r k

/-! The compiler specialises the thread step at `LogMem` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `LogMem`, as the main thread (compilation staged). -/
def logMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG LogMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `LogMem` (compilation staged). -/
def logSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG LogMem) :
    MG LogMem (TCtlG LogMem ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `LogMem` (compilation staged). -/
def logMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) : MG LogMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` in the pool over the logging heap (`LogMem`), the module's `spawns`. -/
def runLog (src : String) (sched : Nat → Nat) : String :=
  match loadMain src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := LogMem) {} m) (porc sched)
        (logThreadsInit (entrySetup m f []) m.spawns) with
    | .ret _ (r, k) => endOf r k
    | .div _ => "diverges"

/-- How a fuelled pool run halted: as `endOf`, or out of fuel, or stuck. -/
def haltEnd {μ H C : Type} : PHaltG μ H C → String
  | .done _ (r, k) => endOf r k
  | .outOfFuel .. => "out of fuel"
  | .stuck _ => "stuck"

/-- Run `main` of `src` in the pool over the poisoning heap, with the registry (`RPMem`) or
without (`PMem`), under the schedule of seed `n` (`POrc.ofSeed`), the module's `spawns`. Seed `0` runs
the first ready thread at every step, so a `main` that waits for another thread runs out of fuel;
the waiting program takes the pseudo-random seeds. -/
def runP (reg : Bool) (src : String) (n : Nat) : String :=
  match loadMain src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    if reg then haltEnd (pRunRWith {} m (entrySetup m f []) (POrc.ofSeed n) 100000 [])
    else haltEnd (pRunWith {} m (entrySetup m f []) (POrc.ofSeed n) 100000 [])

/-- Run `main` of `src` in the pool over the registry (`RMem`, `runThreadsR`: the interpreter's
record in a module that spawns) under `sched`: as `endOf`, the UB's message included. -/
def runR (src : String) (sched : Nat → Nat) : String :=
  match loadMain src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR {} m f [] (porc sched) with
    | .ret _ (r, k) => endOf r k
    | .div _ => "diverges"

/-- The verdict on an access to another thread's `alloca` that only `memory(...)`'s exemption could
allow (`StG.exemptUnknown`), as `describe` renders it for thread `0`. -/
def otherStackUnsup : String :=
  "LLVM2Lean.IR.Outcome.unsupported\n  " ++ ("memory(...): an access to another thread's stack " ++
    "block, which LangRef's exemption of allocas may or may not cover").quote ++ " in 0"

-- Another thread's `alloca` made during the call is not exempt, and whether LangRef's exemption of
-- allocas ("not externally observable") covers it is not settled: `unsupported` in `main`.
#guard scheds.all fun s => runR otherAlloca s == otherStackUnsup
#guard endsLogR {} otherAlloca == [otherStackUnsup]
#guard scheds.all fun s => runLog otherAlloca s == otherStackUnsup
#guard [1, 2, 3].all fun n => runP true otherAlloca n == otherStackUnsup
#guard [1, 2, 3].all fun n => runP false otherAlloca n == otherStackUnsup
-- Without the registry, over the whole memory: the block count alone, no UB.
#guard scheds.all fun s => runPoolMem otherAlloca s == "exit 7"

-- The control: the call's own `alloca` and its callee's are exempt after the spawn.
#guard scheds.all fun s => runPool ownAlloca s == "exit 3"
#guard endsLogR {} ownAlloca == ["exit 3"]
#guard scheds.all fun s => runLog ownAlloca s == "exit 3"
#guard (List.range 4).all fun n => runP true ownAlloca n == "exit 3"
#guard (List.range 4).all fun n => runP false ownAlloca n == "exit 3"

/-- `f`, `memory(none)`, passes its `alloca` by value to `g`, which reads its copy; with `spawns`
the module declares `pthread_create`, which it never calls. -/
def copyRead (spawns : Bool) : String :=
  (if spawns then "declare i32 @pthread_create(ptr, ptr, ptr, ptr)\n" else "") ++ "
define i8 @g(ptr byval(i8) align 1 %p) {
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
define i8 @f() memory(none) {
  %x = alloca i8, align 1
  store i8 5, ptr %x, align 1
  %v = call i8 @g(ptr byval(i8) align 1 %x)
  ret i8 %v
}
define i32 @main() {
  %v = call i8 @f()
  %r = zext i8 %v to i32
  ret i32 %r
}"

-- A module that does not spawn: the copy, made during `f`'s call, is exempt at every heap.
#guard runR (copyRead false) (fun _ => 0) == "ret 5"
#guard runPoolMem (copyRead false) == "ret 5"
#guard runLog (copyRead false) (fun _ => 0) == "ret 5"
#guard runP true (copyRead false) 0 == "ret 5"
#guard runP false (copyRead false) 0 == "ret 5"
-- A module that declares `pthread_create` and runs one thread: the same verdict at the record and
-- at every race run, the copy noted on the running thread's stack and exempt.
#guard scheds.all fun s => runR (copyRead true) s == "exit 5"
#guard endsLogR {} (copyRead true) == ["exit 5"]
#guard scheds.all fun s => runLog (copyRead true) s == "exit 5"
#guard [0, 1, 2, 3].all fun n => runP true (copyRead true) n == "exit 5"
#guard [0, 1, 2, 3].all fun n => runP false (copyRead true) n == "exit 5"
-- Without the registry, over the whole memory: the block count, the copy exempt.
#guard runPoolMem (copyRead true) == "exit 5"

/-- `f`, `memory(write, inaccessiblemem: readwrite)`, passes its `alloca` by value to `g`, which
writes its copy, makes the run's first spawn, then reads the copy back; `main` branches on it. -/
def copyMidSpawn : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %a) {
  ret ptr null
}
define i8 @g(ptr byval(i8) align 1 %p) {
  %t = alloca i64, align 8
  store i8 5, ptr %p, align 1
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
define i8 @f() memory(write, inaccessiblemem: readwrite) {
  %x = alloca i8, align 1
  store i8 0, ptr %x, align 1
  %v = call i8 @g(ptr byval(i8) align 1 %x)
  ret i8 %v
}
define i32 @main() {
  %v = call i8 @f()
  %c = icmp eq i8 %v, 5
  br i1 %c, label %ok, label %bad
ok:
  ret i32 5
bad:
  ret i32 9
}"

-- The write before the spawn counts after it: `exit 5` at every heap.
#guard scheds.all fun s => runR copyMidSpawn s == "exit 5"
#guard runPoolMem copyMidSpawn == "exit 5"
#guard endsLogR {} copyMidSpawn == ["exit 5"]
#guard scheds.all fun s => runLog copyMidSpawn s == "exit 5"
#guard [0, 1, 2, 3].all fun n => runP true copyMidSpawn n == "exit 5"
#guard [0, 1, 2, 3].all fun n => runP false copyMidSpawn n == "exit 5"

end LLVM2Lean.Tests.IR.Concurrency.Registry.OwnAlloca
