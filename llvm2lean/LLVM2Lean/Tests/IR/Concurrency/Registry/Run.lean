import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# Tests of the thread program over the registry (`tstepR`, `IR/Concurrency/ThreadReg.lean`)

* A thread's entries go when it ends inside a rooted call (`pthread_exit`), and stay while it is
  blocked there: a free of a `nofreeobj` argument's object by another thread is defined after the
  first, UB during the second (`exitInCall`, `blockedInCall`).
* Programs whose functions make no root run over the registry as without it, schedule for
  schedule (the thread tests of `LLVM2Lean/Tests/IR/Concurrency/Thread.lean`, which run over the registry
  since it was wired, pinned their verdicts without it).
* `tstepR_inert`, instantiated on a child's first step, which finishes it (the drop branch of
  `StG.regLeave`), from the state the pool builds for it (its parent's id).
* Simultaneous joins of one thread (`joinNote`, `IR/Concurrency/ThreadLib.lean`): UB when the
  second join blocks while the first has not returned, whether the joined thread ends or never
  does, over the registry and without it (the step judges them, before the pool sees the second
  wait, which it would fault, `JoinFail.pending`). The UB comes before the join's own
  `unsupported` answers; a poison id is `unsupported` first.

The verdicts the registry changes (`noalias`, `nofreeobj`, `captures`, the environment's held
pointers) are pinned in `LLVM2Lean/Tests/IR/Concurrency/xthread/Pinned.lean`.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.Run

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread
variable {w : Who}

/-! ## A thread's end drops its entries; a blocked thread keeps them -/

/-- A worker ends its thread with `pthread_exit` inside `f(ptr nofreeobj %p)`; `main` joins it and
frees the object. The worker's entries go with its end (`Reg.dropThread`), so the free is
defined. -/
def exitInCall : String := "
@obj = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofreeobj %p) {
  call void @pthread_exit(ptr null)
  unreachable
}
define ptr @worker(ptr %arg) {
  %p = load ptr, ptr @obj, align 8
  call void @f(ptr %p)
  ret ptr null
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  call void @free(ptr %m)
  ret i32 0
}"

/-- The worker stays in `f(ptr nofreeobj %p)` for good, after telling `main` it entered; `main` then
frees the object: UB in `main` over the registry (`LangRef c46feed:1594-1606`), defined without
it. -/
def blockedInCall : String := "
@obj = global ptr null
@in = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofreeobj %p) {
entry:
  store atomic i32 1, ptr @in release, align 4
  br label %spin
spin:
  br label %spin
}
define ptr @worker(ptr %arg) {
  %p = load ptr, ptr @obj, align 8
  call void @f(ptr %p)
  ret ptr null
}
define i32 @main() {
entry:
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %wait
wait:
  %i = load atomic i32, ptr @in acquire, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  call void @free(ptr %m)
  ret i32 0
}"

/-- Main first for `k` pool steps, then round robin. -/
def scheds : List (Nat → Nat) := (List.range 20).map fun k n => if n < k then 0 else n

#guard scheds.all fun s => runPool exitInCall s == "exit 0"
#guard scheds.all fun s => runPool blockedInCall s == "ub in 0"
#guard scheds.all fun s => runPoolMem blockedInCall s == "exit 0"

/-! ## Without roots, over the registry as without it -/

#guard [createJoin, joinResult, selfIds, exitNested, exitDangling, joinTwice, leakAct, ownAct, race,
  prints].all fun p => scheds.all fun s => runPool p s == runPoolMem p s

/-! ## `tstepR_inert` on a finishing step -/

/-- A child thread's state over the registry, before its first step: it holds its parent's id
(`StG.child`), here the main thread's. -/
def s₀ : StG RMem := { mem := { base := Mem.empty, self := .root } }

/-- A machine whose entry call returned: the thread's next step finishes it. -/
def cfin : TCtlG RMem := .mach (.ret (.ret .unit) [])

/-- `tstepT` finishes thread `[0]` from its state as the step over the registry enters it: no
event, its state entered (`StG.enterThread`). -/
theorem fin_step (m : Module) (o : Orc) :
    (tstepT {} m [0] cfin).run o (s₀.regEnter [0]) =
      .ret [] (.ok (.done (.ret .unit)), StG.enterThread (Tid.enc [0]) (s₀.regEnter [0])) := by
  rfl

/-- The step over the registry is the same: the empty registry stays empty when the thread's
entries are dropped. -/
example (m : Module) (o : Orc) :
    (tstepR {} m [0] cfin).run o s₀ =
      .ret [] (.ok (.done (.ret .unit)), StG.enterThread (Tid.enc [0]) (s₀.regEnter [0])) :=
  tstepR_inert (fin_step m o) rfl rfl rfl (by simp [StG.enterThread, StG.regEnter, s₀])
    fun _ h => by cases h; rfl

/-! ## Simultaneous joins of one thread (`joinNote`) -/

/-- The UB message of `main`'s run of `src` under `sched` over the registry, or `""`. -/
def ubWhy (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error _ => ""
  | .ok (m, f) =>
    match runThreadsR {} m f [] (porc sched) with
    | .ret _ (.error (_, .err (.ub why)), _) => why
    | _ => ""

/-- The UB message of `main`'s run of `src` under `sched` over the whole memory, without the
registry (`runThreads`), or `""`. -/
def ubWhyMem (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error _ => ""
  | .ok (m, f) =>
    match runThreads {} m f [] (porc sched) with
    | .ret _ (.error (_, .err (.ub why)), _) => why
    | _ => ""

/-- The message of a join of a thread another thread's join of which has not returned. -/
def simulMsg : String := "pthread_join: simultaneous joins of one thread"

/-- `main` holds a mutex and creates `@blocker`, which waits for it for good, then two `@joiner`s,
which both join `@blocker`, then joins the first joiner: every thread ends blocked. The second
join of `@blocker` is UB when it blocks (POSIX `pthread_join`: "multiple simultaneous calls"), over
the registry and without it (`joinNote`), before the pool sees the second wait, which it would
fault (`JoinFail.pending`). -/
def joinNeverEnds : String := "
@m = global [40 x i8] zeroinitializer, align 8
@c = global i64 0, align 8
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_mutex_lock(ptr)
define ptr @blocker(ptr %arg) {
  %l = call i32 @pthread_mutex_lock(ptr @m)
  ret ptr null
}
define ptr @joiner(ptr %arg) {
  %id = load i64, ptr @c, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret ptr null
}
define i32 @main() {
  %l = call i32 @pthread_mutex_lock(ptr @m)
  %tc = alloca i64, align 8
  %rc = call i32 @pthread_create(ptr %tc, ptr null, ptr @blocker, ptr null)
  %c = load i64, ptr %tc, align 8
  store i64 %c, ptr @c, align 8
  %ta = alloca i64, align 8
  %ra = call i32 @pthread_create(ptr %ta, ptr null, ptr @joiner, ptr null)
  %tb = alloca i64, align 8
  %rb = call i32 @pthread_create(ptr %tb, ptr null, ptr @joiner, ptr null)
  %a = load i64, ptr %ta, align 8
  %ja = call i32 @pthread_join(i64 %a, ptr null)
  ret i32 0
}"

#guard scheds.all fun s => (runPool joinNeverEnds s).startsWith "ub in "
#guard scheds.all fun s => (ubWhy joinNeverEnds s).startsWith simulMsg
#guard scheds.all fun s => (runPoolMem joinNeverEnds s).startsWith "ub in "
#guard scheds.all fun s => (ubWhyMem joinNeverEnds s).startsWith simulMsg

/-- The same two joins of a thread that returns at once, `main` joining both joiners: under every
schedule UB, at the second join's block when the first has not returned (`joinNote`), else at its
wake (the pool's `joined` fault); some schedule meets the first, with or without the registry. -/
def joinEnds : String := "
@c = global i64 0, align 8
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @quick(ptr %arg) {
  ret ptr null
}
define ptr @joiner(ptr %arg) {
  %id = load i64, ptr @c, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret ptr null
}
define i32 @main() {
  %tc = alloca i64, align 8
  %rc = call i32 @pthread_create(ptr %tc, ptr null, ptr @quick, ptr null)
  %c = load i64, ptr %tc, align 8
  store i64 %c, ptr @c, align 8
  %ta = alloca i64, align 8
  %ra = call i32 @pthread_create(ptr %ta, ptr null, ptr @joiner, ptr null)
  %tb = alloca i64, align 8
  %rb = call i32 @pthread_create(ptr %tb, ptr null, ptr @joiner, ptr null)
  %a = load i64, ptr %ta, align 8
  %ja = call i32 @pthread_join(i64 %a, ptr null)
  %b = load i64, ptr %tb, align 8
  %jb = call i32 @pthread_join(i64 %b, ptr null)
  ret i32 0
}"

#guard scheds.all fun s =>
  let r := runPool joinEnds s
  r.startsWith "ub in " || r.startsWith "join fault "
#guard scheds.any fun s => (ubWhy joinEnds s).startsWith simulMsg
#guard scheds.all fun s =>
  let r := runPoolMem joinEnds s
  r.startsWith "ub in " || r.startsWith "join fault "
#guard scheds.any fun s => (ubWhyMem joinEnds s).startsWith simulMsg

/-! `main` joins its worker twice in sequence (`joinTwice`, `Tests/IR/Concurrency/Thread.lean`, which
pins the run over the registry): the first join has returned when the second blocks, so the joins
are not simultaneous, and the second is the pool's `joined` fault at its wake without the registry
too. -/

#guard runPoolMem joinTwice == "join fault 0 1"

/-- `joinNeverEnds` with the second joiner's call barred from reading the thread library's state
(`memory(argmem: readwrite)`, which `unsupported` answers, `threadPending`): when it blocks after
the other joiner, its UB comes first, since the refusal does not bear on which thread it joins;
when it blocks first, the run stops at its refusal. -/
def joinBarred : String := "
@m = global [40 x i8] zeroinitializer, align 8
@c = global i64 0, align 8
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_mutex_lock(ptr)
define ptr @blocker(ptr %arg) {
  %l = call i32 @pthread_mutex_lock(ptr @m)
  ret ptr null
}
define ptr @joiner(ptr %arg) {
  %id = load i64, ptr @c, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret ptr null
}
define ptr @barred(ptr %arg) {
  %id = load i64, ptr @c, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null) #0
  ret ptr null
}
define i32 @main() {
  %l = call i32 @pthread_mutex_lock(ptr @m)
  %tc = alloca i64, align 8
  %rc = call i32 @pthread_create(ptr %tc, ptr null, ptr @blocker, ptr null)
  %c = load i64, ptr %tc, align 8
  store i64 %c, ptr @c, align 8
  %ta = alloca i64, align 8
  %ra = call i32 @pthread_create(ptr %ta, ptr null, ptr @joiner, ptr null)
  %tb = alloca i64, align 8
  %rb = call i32 @pthread_create(ptr %tb, ptr null, ptr @barred, ptr null)
  %a = load i64, ptr %ta, align 8
  %ja = call i32 @pthread_join(i64 %a, ptr null)
  ret i32 0
}
attributes #0 = { memory(argmem: readwrite) }"

#guard scheds.all fun s =>
  let r := runPoolMem joinBarred s
  r.startsWith "ub in " || (r.splitOn "unsupported").length > 1
#guard scheds.any fun s => (ubWhyMem joinBarred s).startsWith simulMsg
#guard scheds.any fun s => (ubWhy joinBarred s).startsWith simulMsg

/-! ## A dead `alloca` off the running thread's frames, through an integer (ledger row R36)

In a module that spawns, each thread's stack is its own (`WithReg.ownFrames`): a dead `alloca` off
the running thread's frames may be another thread's outside its lifetime, which still holds its
address, or one the running thread's own stack end left dead, which does not (`HeapReg.oneStack`,
`StG.holds`). Exposure then neither resolves nor judges the use: `unsupported`. Over the whole
memory alone the returned frame's object holds no address: UB, as in LLVM's interpreter
(`Tests/IR/Sem/Prov.lean`, `lifetimes "popped"`). -/

/-- `main` calls `g`, which returns its `alloca`'s address, and loads through it; `spawn` runs
before. -/
def endedFrame (spawn : String) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define i64 @g() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  ret i64 %i
}
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
" ++ spawn ++ "
  %i = call i64 @g()
  %p = inttoptr i64 %i to ptr
  %v = load i32, ptr %p, align 4
  ret i32 0
}"

/-- A worker spawned and joined. -/
def spawnJoin : String := "  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)"

#guard (runPool (endedFrame spawnJoin)).startsWith
  "LLVM2Lean.IR.Outcome.unsupported\n  \"memory access through a pointer without provenance"

end LLVM2Lean.Tests.IR.Concurrency.Registry.Run
