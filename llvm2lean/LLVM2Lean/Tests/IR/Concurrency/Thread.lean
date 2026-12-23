import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.ThreadExec

/-!
# Tests of LLVM threads in the pool (`LLVM2Lean/IR/Concurrency/Thread.lean`)

Programs in `.ll` text, parsed, elaborated, checked and run in the pool over the registry of live
rooted activations (`runThreadsR`) under a schedule: the scheduler's answer at pool step `n` indexes the threads that can move
(`Cfg.pick`), every thread at the zero oracle.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Thread

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-- The pool's oracle: every thread at the zero oracle, the schedule `sched`. -/
def porc (sched : Nat → Nat) : POrc := { thr := fun _ => Orc.zero, sched }

/-- How a pool run ended, with what it printed: `exit c`, a thread's other outcome, a join
fault, `ret v` when the main thread finished with `v` (a module that does not spawn, whose main
thread ends as the sequential run does), or the stop with every thread finished or blocked. -/
def describe {μ σ C Mv : Type} (l : List (Ev Event Mv)) (r : Except (Tid × Fault Outcome) Unit)
    (k : Cfg σ μ Event C Ret) : String :=
  let out := l.filterMap fun
    | (_, .ev (.out 1 bs)) => some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
    | _ => none
  let end_ := match r, k.thr.map (·.status) with
    | .ok (), [.done (.ret (.int _ (.val x)))] => s!"ret {x.toNat}"
    | .ok (), _ => "stop"
    | .error (_, .err (.exit c)), _ => s!"exit {c.toNat}"
    | .error (i, .err (.ub _)), _ => s!"ub in {i.enc}"
    | .error (i, .err e), _ => s!"{repr e} in {i.enc}"
    | .error (i, .join t _), _ => s!"join fault {i.enc} {t.enc}"
    | .error (i, .bar b _), _ => s!"barrier fault {i.enc} {b.enc}"
  String.join out ++ end_

/-- Parse, elaborate, check and run `main` of `src` in the pool under `sched`, over the registry
of live rooted activations (`runThreadsR`, docs: threads and GPU launches, "Activations across
threads"), as the interpreter runs a module that spawns. -/
def runPool (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR {} m f [] (porc sched) with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-- The same over the whole memory, without the registry (`runThreads`): each thread judges an
access, a free and a root's liveness by its own activations only. -/
def runPoolMem (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads {} m f [] (porc sched) with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-! ## The smallest program: one thread writes a global, `main` joins and returns it -/

def createJoin : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define ptr @worker(ptr %arg) {
  store i32 42, ptr @g
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @g
  ret i32 %v
}"

-- Main first at every step (the child runs only while main is blocked), the child first, and
-- alternation: the join orders the child's store before main's load.
#guard runPool createJoin == "exit 42"
#guard runPool createJoin (fun n => n) == "exit 42"
#guard runPool createJoin (fun _ => 1) == "exit 42"

/-- The outcomes of `src` over the schedules that run the main thread first for `k` pool steps,
then the thread at index `1` among those that can move, for `k < bound`: sorted, without
duplicates. -/
def outcomes (src : String) (bound : Nat := 40) : List String :=
  let rs := (List.range bound).map fun k => runPool src (fun n => if n < k then 0 else 1)
  (rs.foldl (fun acc r => if acc.contains r then acc else r :: acc) []).mergeSort (· ≤ ·)

/-! ## Results through `pthread_join`, `pthread_self`, `pthread_exit` -/

/-- The child writes through its argument and returns it; `main` reads the joined result. -/
def joinResult : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define ptr @worker(ptr %arg) {
  store i32 5, ptr %arg
  ret ptr %arg
}

define i32 @main() {
  %t = alloca i64
  %res = alloca ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr @g)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr %res)
  %p = load ptr, ptr %res
  %v = load i32, ptr %p
  %s = add i32 %v, %j
  ret i32 %s
}"

#guard runPool joinResult == "exit 5"
#guard outcomes joinResult == ["exit 5"]

/-- `pthread_self` is the code of the pool's id plus one (`threadIdVal`): `1` for `main`, `2` for
its first child (`[0]`, code `1`); `pthread_create` stores the same id. -/
def selfIds : String := "
@g = global i64 7
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i64 @pthread_self()

define ptr @worker(ptr %arg) {
  %me = call i64 @pthread_self()
  store i64 %me, ptr @g
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %c = load i64, ptr @g
  %me = call i64 @pthread_self()
  %x = mul i64 %c, 10
  %y = add i64 %x, %me
  %z = mul i64 %id, 100
  %w = add i64 %y, %z
  %v = trunc i64 %w to i32
  ret i32 %v
}"

#guard runPool selfIds == "exit 221"

/-- No thread's `pthread_t` is `0` (glibc's never is): `main`'s `pthread_self() == 0` is false, in
a module that spawns and in one that does not. -/
def selfZero (spawns : Bool) : String := (if spawns then "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)" else "") ++ "
declare i64 @pthread_self()
define i32 @main() {
  %s = call i64 @pthread_self()
  %z = icmp eq i64 %s, 0
  %r = zext i1 %z to i32
  ret i32 %r
}"

#guard runPool (selfZero true) == "exit 0"
#guard runPool (selfZero false) == "ret 0"

/-- `pthread_exit` from a nested call ends the thread with its value. -/
def exitNested : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)

define void @leave(ptr %v) {
  call void @pthread_exit(ptr %v)
  unreachable
}

define ptr @worker(ptr %arg) {
  %local = alloca i32
  call void @leave(ptr @g)
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %res = alloca ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr %res)
  %p = load ptr, ptr %res
  %e = icmp eq ptr %p, @g
  %v = zext i1 %e to i32
  ret i32 %v
}"

#guard runPool exitNested == "exit 1"

/-- The child's stack ends with it: a pointer to its `alloca`, returned through `pthread_exit`, is
dangling in `main` (UB to load). -/
def exitDangling : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)

define ptr @worker(ptr %arg) {
  %local = alloca i32
  store i32 3, ptr %local
  call void @pthread_exit(ptr %local)
  unreachable
}

define i32 @main() {
  %t = alloca i64
  %res = alloca ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr %res)
  %p = load ptr, ptr %res
  %v = load i32, ptr %p
  ret i32 %v
}"

#guard runPool exitDangling == "ub in 0"

/-- The child's `byval` copies end with it: `@leave` receives a copy of the worker's `alloca` and
returns a pointer to it through `pthread_exit`; `main` loads through it after the join (UB: the copy
ended with the thread, `freeThreadStack`). With `@leave` `nofree` (`attr`), the exit frees the
worker's `alloca` and the copy passed to `@leave`, both made before `@leave`'s entry: only the
function's `nofree` forbids it, whose breach LangRef gives no consequence, so the exit is
`unsupported` in the worker. -/
def exitCopy (attr : String := "") : String := s!"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)

define void @leave(ptr byval(i32) align 4 %c) {attr} \{
  call void @pthread_exit(ptr %c)
  unreachable
}

define ptr @worker(ptr %arg) \{
  %local = alloca i32
  store i32 3, ptr %local
  call void @leave(ptr byval(i32) align 4 %local)
  unreachable
}

define i32 @main() \{
  %t = alloca i64
  %res = alloca ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr %res)
  %p = load ptr, ptr %res
  %v = load i32, ptr %p
  ret i32 %v
}"

#guard runPool (exitCopy) == "ub in 0"
#guard runPoolMem (exitCopy) == "ub in 0"
#guard (runPool (exitCopy "nofree")).startsWith "LLVM2Lean.IR.Outcome.unsupported"
#guard (runPoolMem (exitCopy "nofree")).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-- A `nofree` start routine ends its thread with `pthread_exit`: the blocks the exit frees, its own
`alloca` and the copy it made for `@leave`, were made after its entry, so the exit breaks no
`nofree` (`freeThreadStack`). -/
def exitNofreeOwn : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)

define void @leave(ptr byval(i32) align 4 %c) {
  call void @pthread_exit(ptr null)
  unreachable
}

define ptr @worker(ptr %arg) nofree {
  %local = alloca i32
  store i32 3, ptr %local
  call void @leave(ptr byval(i32) align 4 %local)
  unreachable
}

define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

#guard runPool exitNofreeOwn == "exit 0"
#guard runPoolMem exitNofreeOwn == "exit 0"

/-! ## Faults and `unsupported` calls -/

/-- `main` joins itself, a thread that was never created, and a thread twice: each is the pool's
join fault (a thread's `pthread_t` is the code of its id plus one; the runs print codes: `4` names
`[0, 0]`, code `3`, never created). In a module that does not declare `pthread_create` there is
no pool request: such a join is UB at once (`oneThreadNext`); so is a join of `0`, no thread's id. -/
def joinSelf (spawns : Bool) : String := (if spawns then "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)" else "") ++ "
declare i32 @pthread_join(i64, ptr)
declare i64 @pthread_self()
define i32 @main() {
  %s = call i64 @pthread_self()
  %j = call i32 @pthread_join(i64 %s, ptr null)
  ret i32 0
}"

#guard runPool (joinSelf true) == "join fault 0 0"
#guard runPool (joinSelf false) == "ub in 0"

def joinNone (spawns : Bool) : String := (if spawns then "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)" else "") ++ "
declare i32 @pthread_join(i64, ptr)
define i32 @main() {
  %j = call i32 @pthread_join(i64 4, ptr null)
  ret i32 0
}"

#guard runPool (joinNone true) == "join fault 0 3"
#guard runPool (joinNone false) == "ub in 0"

def joinZero : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define i32 @main() {
  %j = call i32 @pthread_join(i64 0, ptr null)
  ret i32 0
}"

#guard runPool joinZero == "ub in 0"

def joinTwice : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %k = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

#guard runPool joinTwice == "join fault 0 1"

/-! ## `nosync`

`pthread_create` and `pthread_join` synchronise with another thread when they succeed, so each is
UB inside a live `nosync` activation where it makes its edge (`threadNosync`: a create at the spawn,
a join when it returns; LangRef `nosync`: "If a `nosync` function does ever synchronize with
another thread, the behavior is undefined"); a create that fails or a join that never returns is
not. `pthread_exit` synchronises only with a later join, which the thread cannot see: under
`nosync` it is `unsupported`. The same calls outside `nosync` are defined. The mutex, condition
and guard calls that may synchronise are `unsupported` under `nosync`, after their step's UB
(`syncPending`; their tests are in `ThreadSync.lean`). -/

/-- `@spawnIt` creates a thread; `nosync` on it or not. -/
def nosyncCreate (ns : Bool) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define void @spawnIt(ptr %t) " ++ (if ns then "nosync " else "") ++ "{
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  ret void
}
define i32 @main() {
  %t = alloca i64
  call void @spawnIt(ptr %t)
  ret i32 0
}"

#guard runPool (nosyncCreate true) == "ub in 0"
#guard runPool (nosyncCreate false) == "exit 0"

/-- `@joinIt` joins a thread; `nosync` on it or not. -/
def nosyncJoin (ns : Bool) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define void @joinIt(i64 %id) " ++ (if ns then "nosync " else "") ++ "{
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  call void @joinIt(i64 %id)
  ret i32 0
}"

#guard runPool (nosyncJoin true) == "ub in 0"
#guard runPool (nosyncJoin false) == "exit 0"

/-- `@joinIt` joins a thread that never ends (it joins `main`, `pthread_t` `1`, which waits for
it): the join never returns, so it makes no edge and `nosync` is not broken; the pool stops with
both threads blocked, as without `nosync`. -/
def nosyncJoinStuck (ns : Bool) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  %j = call i32 @pthread_join(i64 1, ptr null)
  ret ptr null
}
define void @joinIt(i64 %id) " ++ (if ns then "nosync " else "") ++ "{
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  call void @joinIt(i64 %id)
  ret i32 0
}"

#guard runPool (nosyncJoinStuck true) == "stop"
#guard runPool (nosyncJoinStuck false) == "stop"

/-- The child ends through `@leave`, which calls `pthread_exit`; `nosync` on it or not. -/
def nosyncExit (ns : Bool) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)
define void @leave() " ++ (if ns then "nosync " else "") ++ "{
  call void @pthread_exit(ptr null)
  unreachable
}
define ptr @worker(ptr %arg) {
  call void @leave()
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

-- the child (`[0]`, code `1`) stops at `unsupported`: whether a join follows is not its to see
#guard (runPool (nosyncExit true)).startsWith "LLVM2Lean.IR.Outcome.unsupported"
#guard (runPool (nosyncExit true)).endsWith " in 1"
#guard runPool (nosyncExit false) == "exit 0"

/-- A thread attribute is `unsupported`, and so is a start routine of another type (LangRef
leaves a mismatched signature to the target). -/
def withAttr : String := "
@a = global [64 x i8] zeroinitializer
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr @a, ptr @worker, ptr null)
  ret i32 0
}"

#guard (runPool withAttr).startsWith "LLVM2Lean.IR.Outcome.unsupported"

def badStart : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @worker(i32 %arg) {
  ret i32 0
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  ret i32 0
}"

#guard (runPool badStart).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-- A start routine that is no function (a global variable) is UB. -/
def dataStart : String := "
@a = global [64 x i8] zeroinitializer
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @a, ptr null)
  ret i32 0
}"

#guard runPool dataStart == "ub in 0"

/-- A start routine without provenance at address `addr` (`inttoptr`), `pthread_create` called with
`attr`: at a nonzero address `unsupported` (`startCode`: `inttoptr` may have based it on a function
the semantics does not track); at address 0, a null pointer, UB (an invalid argument, POSIX 2.1.1).
The refusal comes after the UB of its step: under the call's `nosync`, or a `memory(...)` that
excludes the store of the id at `*t`, the step is UB. -/
def noprovStart (addr : Nat) (attr : String := "") : String := s!"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @main() \{
  %t = alloca i64
  %s = inttoptr i64 {addr} to ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr %s, ptr null) {attr}
  ret i32 0
}"

#guard runPool (noprovStart 64) == "LLVM2Lean.IR.Outcome.unsupported\n  " ++
  "pthread_create: a start routine without provenance (inttoptr): the function it is based on is \
    not tracked".quote ++ " in 0"
#guard runPool (noprovStart 0) == "ub in 0"
#guard runPool (noprovStart 64 "nosync") == "ub in 0"
#guard runPool (noprovStart 64 "memory(argmem: read, inaccessiblemem: readwrite, errnomem: readwrite)")
  == "ub in 0"

/-! ## Arguments and `memory(...)`

A poison argument is `unsupported` (no standard says what the library does with it); `noundef` on
the declaration makes it UB, as for any call. A write is judged where the call makes it: the
library's state at the spawn (or the join's return), `*t` by the call's `argmem`, each UB when a
right excludes it; a read a right excludes, and a possible `errno` write, are `unsupported`
(`threadPending`), after the UB the step decides. -/

/-- `pthread_join` of a poison id, its parameter `noundef` or not. -/
def joinPoison (nu : Bool) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64 " ++ (if nu then "noundef" else "") ++ ", ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %j = call i32 @pthread_join(i64 poison, ptr null)
  ret i32 0
}"

#guard (runPool (joinPoison false)).startsWith "LLVM2Lean.IR.Outcome.unsupported"
#guard runPool (joinPoison true) == "ub in 0"

/-- `pthread_create` called under `memory(...)` `attr` (on the call). -/
def createUnder (attr : String) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null) " ++ attr ++ "
  ret i32 0
}"

-- it writes `*t` and its own state: `none` excludes the writes (UB)
#guard runPool (createUnder "memory(none)") == "ub in 0"
-- `read` on its state excludes the state's writes (UB)
#guard runPool (createUnder "memory(argmem: write, inaccessiblemem: read)") == "ub in 0"
-- `write` on its state excludes only the state's reads: `unsupported`
#guard (runPool (createUnder "memory(argmem: write, inaccessiblemem: write)")).startsWith
  "LLVM2Lean.IR.Outcome.unsupported"
-- `errnomem: none` excludes the `errno` write the call may make: `unsupported`
#guard (runPool (createUnder "memory(argmem: write, inaccessiblemem: readwrite)")).startsWith
  "LLVM2Lean.IR.Outcome.unsupported"
#guard runPool (createUnder "memory(argmem: write, inaccessiblemem: readwrite, errnomem: write)") ==
  "exit 0"
-- `argmem: read` excludes the store of the new thread's id at `*t`, which a successful create makes
-- (whatever `memory(...)`'s shape): UB
#guard runPool
  (createUnder "memory(argmem: read, inaccessiblemem: readwrite, errnomem: readwrite)") == "ub in 0"
-- the call's `nosync` (here on the call site): UB at the spawn, before the attribute's `unsupported`
#guard runPool (createUnder "nosync") == "ub in 0"

/-- `pthread_create` called from `@spawnIt`, whose `memory(...)` is `attr`. -/
def createIn (attr : String) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define void @spawnIt(ptr %t) " ++ attr ++ " {
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  ret void
}
define i32 @main() {
  %t = alloca i64
  call void @spawnIt(ptr %t)
  ret i32 0
}"

#guard runPool (createIn "memory(argmem: readwrite, inaccessiblemem: read)") == "ub in 0"
#guard (runPool (createIn "memory(argmem: readwrite, inaccessiblemem: write)")).startsWith
  "LLVM2Lean.IR.Outcome.unsupported"
#guard (runPool (createIn "memory(argmem: readwrite, inaccessiblemem: readwrite)")).startsWith
  "LLVM2Lean.IR.Outcome.unsupported"
#guard runPool
  (createIn "memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: readwrite)") ==
    "exit 0"

/-- `pthread_join` called from `@joinIt`, whose `memory(...)` is `attr`: the join writes the
library's state when it returns. -/
def joinIn (attr : String) : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define void @joinIt(i64 %id) " ++ attr ++ " {
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  call void @joinIt(i64 %id)
  ret i32 0
}"

-- `inaccessiblemem: read` excludes the state's write at the join's return: UB there
#guard runPool (joinIn "memory(argmem: readwrite, inaccessiblemem: read, errnomem: readwrite)") ==
  "ub in 0"
#guard runPool
  (joinIn "memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: readwrite)") ==
    "exit 0"

/-! ### Decided UB before `unsupported`

Each step judges the UB it decides before answering `unsupported`. -/

/-- A start routine that is no function, with a poison argument: UB (the poison argument is only
`unsupported`). -/
def dataStartPoison : String := "
@a = global [64 x i8] zeroinitializer
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @a, ptr poison)
  ret i32 0
}"

#guard runPool dataStartPoison == "ub in 0"

/-- `main` joins itself (its `pthread_t` is `1`), with a poison `ret`: UB. -/
def selfJoinPoison : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %j = call i32 @pthread_join(i64 1, ptr poison)
  ret i32 0
}"

#guard runPool selfJoinPoison == "ub in 0"

/-- A thread attribute in a `nosync` call: UB at the spawn (the attribute is `unsupported`). -/
def attrNosync : String := "
@a = global [64 x i8] zeroinitializer
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr @a, ptr @worker, ptr null) nosync
  ret i32 0
}"

#guard runPool attrNosync == "ub in 0"

/-- A `ptr (ptr)` start routine whose parameter carries an ABI attribute (`byval`), which the
library's call does not pass: `unsupported`. -/
def abiStart : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr byval(i64) %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %x = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %x)
  ret i32 0
}"

#guard (runPool abiStart).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-- The child calls `pthread_exit` from a function it invoked, with a cleanup landing pad that
glibc's forced unwinding would run: `unsupported` in the child. -/
def exitInvoke : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)
declare i32 @__gxx_personality_v0(...)
define void @leave() {
  call void @pthread_exit(ptr null)
  unreachable
}
define ptr @worker(ptr %arg) personality ptr @__gxx_personality_v0 {
entry:
  invoke void @leave() to label %ok unwind label %lp
ok:
  ret ptr null
lp:
  %x = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %x
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

#guard (runPool exitInvoke).startsWith "LLVM2Lean.IR.Outcome.unsupported"
#guard (runPool exitInvoke).endsWith " in 1"

/-- `pthread_exit` in `main` and `exit` in another thread are `unsupported`. -/
def exitMain : String := "
declare void @pthread_exit(ptr)
define i32 @main() {
  call void @pthread_exit(ptr null)
  unreachable
}"

#guard (runPool exitMain).startsWith "LLVM2Lean.IR.Outcome.unsupported"

def exitChild : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @exit(i32)
define ptr @worker(ptr %arg) {
  call void @exit(i32 5)
  unreachable
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

#guard (runPool exitChild).endsWith "in 1"
#guard (runPool exitChild).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-! ## The end of the process, and interleavings -/

/-- `main` returns while its child loops forever: the process ends (`exit 3`). -/
def mainEnds : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @worker(ptr %arg) {
  br label %loop
loop:
  br label %loop
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  ret i32 3
}"

#guard runPool mainEnds == "exit 3"

/-- `mainEnds` elaborated, and its `main`. -/
def mainEndsM : Module := match elaborateText mainEnds with
  | .ok m => m
  | .error _ => default

def mainEndsF : FnId := (mainEndsM.funcs.findIdx? (·.name == "main")).getD 0

/-- How the executed run of `mainEnds` ends under the seed `N`'s schedule (`schedOf`): the thread
that faulted, its exit status, and whether each thread was running at that point. -/
def mainEndsEnd (N : Nat) : Option (Tid × Nat × List Bool) :=
  match runPoolN {} mainEndsM (porc (schedOf N)) 1000 (threadsInit (entrySetup mainEndsM mainEndsF [])) with
  | .done _ (.error (i, .err (.exit c)), k') =>
    some (i, c.toNat, k'.thr.map fun th => match th.status with | .run _ => true | _ => false)
  | _ => none

-- **`main` returns while its worker runs**, on every sampled schedule: the run ends in `main`'s
-- exit, the worker still running (and `main` at the step that returned).
#guard (List.range 17).all fun N => mainEndsEnd N == some ([], 3, [true, true])

/-- **Under arbitrary continuation the exit ends `mainEnds`'s run too**: the executed run is a run
of arbitrary continuation (`runPoolN_exit_arb`), every such run with the exit ends in it
(`tprog_exit_ends`), and no run continues `main` past its return (`tprog_exit_not_taken`). -/
example {N : Nat} {out : Array (Ev Event Empty)} {k' : Cfg St Heap Event TCtl Ret}
    (h : runPoolN {} mainEndsM (porc (schedOf N)) 1000 (threadsInit (entrySetup mainEndsM mainEndsF []))
      = .done out (.error ([], .err (.exit 3)), k')) :
    (∃ l k A l' k'', PostUB.Reach .arb (tprog {} mainEndsM) (porc (schedOf N))
      (threadsInit (entrySetup mainEndsM mainEndsF [])) l k A ∧
      MoveFault (tprog {} mainEndsM) (porc (schedOf N)) k .root l' (.err (.exit 3)) k'' ∧
        out.toList = l ++ l') ∧
    ∀ L k A, PostUB.Reach .arb (tprog {} mainEndsM) (porc (schedOf N))
      (threadsInit (entrySetup mainEndsM mainEndsF [])) L k A → (.root, Fault.err (Outcome.exit 3)) ∉ A :=
  ⟨tprog_exit_ends (runPoolN_exit_arb _ _ _ _ _ h), fun _ _ _ hr => tprog_exit_not_taken hr .root 3⟩

/-- **The exit is not undefined behaviour**: it is of kind `trap` (`MemInst.kind`), so the run that
ends in it is a run with a fault (`runPoolN_exit_arb`) that `PostUB.Reports` does not count. -/
example (c : BitVec 32) :
    (Fault.err (Outcome.exit c)).kind (tprog {} mainEndsM).kind (tprog {} mainEndsM).poolKinds ≠
      .ub := nofun

/-- **So `arb_sound` applies to threaded programs**: for a model under which `mainEnds` reports no
UB, a consistent run of any replacement of its UB steps that ends in a fault ends, with the same
trace, in a fault of the program that is not `ub`, such as `main`'s exit. -/
example {N : Nat} (Mdl : RunModel (Ev Event Empty))
    (fr : Tid → TCtl → Outcome → Next St Heap TCtl Ret)
    (hno : ¬ PostUB.Reports .arb Mdl (tprog {} mainEndsM) (porc (schedOf N))
      (threadsInit (entrySetup mainEndsM mainEndsF [])))
    {L : List (Ev Event Empty)} {i : Tid} {f : Fault Outcome}
    (h : PostUB.FaultRun .stop { tprog {} mainEndsM with
        step := (tprog {} mainEndsM).replWith fr }
      (porc (schedOf N)) (threadsInit (entrySetup mainEndsM mainEndsF [])) L i f)
    (hm : Mdl (.fin L)) :
    f.kind (tprog {} mainEndsM).kind (tprog {} mainEndsM).poolKinds ≠ .ub ∧
      PostUB.FaultRun .stop (tprog {} mainEndsM) (porc (schedOf N))
        (threadsInit (entrySetup mainEndsM mainEndsF [])) L i f :=
  (arb_sound ((tprog {} mainEndsM).replWith_repl fr) (fun _ => rfl) hno).2 L i f h hm

/-! ## Activation ids are per thread

The child's call of `@u` roots its `readonly` parameter (an activation id of the child's), and
`@u` leaks the pointer through `@leak`. After the join, `main`'s call of `@t` roots its own
`readonly` parameter, and `@t` stores through the leaked pointer. That store is based on the
child's activation, not on `@t`'s: it is defined. With one id space per thread, `@t`'s activation
and the child's would both get the first id, and the store would be judged as based on `@t`'s
`readonly` parameter (UB). -/
def leakAct : String := "
@buf = global i32 0
@other = global i32 0
@leak = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @u(ptr readonly %p) {
  store ptr %p, ptr @leak
  ret void
}
define ptr @worker(ptr %arg) {
  call void @u(ptr @buf)
  ret ptr null
}
define void @t(ptr readonly %r) {
  %q = load ptr, ptr @leak
  store i32 7, ptr %q
  ret void
}
define i32 @main() {
  %th = alloca i64
  %c = call i32 @pthread_create(ptr %th, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %th
  %j = call i32 @pthread_join(i64 %id, ptr null)
  call void @t(ptr @other)
  %v = load i32, ptr @buf
  ret i32 %v
}"

#guard outcomes leakAct == ["exit 7"]

/-- The same store, but through `@t`'s own `readonly` parameter: UB, so the check is on in a
module that spawns (every thread step with `tagged` set and the thread's activation ids). -/
def ownAct : String := "
@other = global i32 0
define void @t(ptr readonly %r) {
  store i32 7, ptr %r
  ret void
}
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @main() {
  call void @t(ptr @other)
  ret i32 0
}"

#guard runPool ownAct == "ub in 0"

/-- A data race under SC: the child stores `1`, `main` stores `2` then loads, before the join.
The load sees `1` when the child's store falls between `main`'s store and load, `2` otherwise. -/
def race : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  store i32 1, ptr @g
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  store i32 2, ptr @g
  %v = load i32, ptr @g
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %v
}"

#guard outcomes race == ["exit 1", "exit 2"]

/-- Output interleaves: the child prints `a`, `main` prints `b`. -/
def prints : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @putchar(i32)
define ptr @worker(ptr %arg) {
  %c = call i32 @putchar(i32 97)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %c = call i32 @putchar(i32 98)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

#guard outcomes prints == ["abexit 0", "baexit 0"]

/-! ## The LLVM machine through the Core's thread semantics

`tprog` is the program of the Core's adapter at the LLVM machine (`tprogG_eq_seq`, `tprogG_step`), so the adapter's
conservative extension (`ThreadSem.run_machine`) gives `tprog_single_mach` again: in a module that
declares no thread-library function, the pool runs as the machine. -/

/-- In a module that does not spawn, `tprog` is the program of the sequential thread semantics. -/
theorem tprog_eq_seq (cfg : SemCfg) {m : Module} (hm : m.spawns = false) :
    tprog cfg m = (haveI : Who := Who.main; threadSemS (H := Mem) cfg m).prog MemInst.heapL
      (fun _ _ => []) MemInst.kind := by
  show tprogG (H := Mem) cfg m = _
  rw [tprogG_eq_seq cfg m hm]
  rfl

example (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (po : POrc) (s : St)
    (ms : MState CallTarget CallFrame Ret) :
    Out.single (tprog cfg m) <$>
        Concurrency.run (tprog cfg m) po (Cfg.init (MemInst.heapL.get s) s (.mach ms)) =
      some <$> T.mapEv (tag0 (M := Empty))
        ((haveI : Who := Who.main; runM (sem cfg m) ms).run (po.thr .root) s) := by
  rw [tprog_eq_seq cfg (Module.spawns_eq_false hm)]
  exact ThreadSem.run_machine (threadSemS_plain cfg m) (threadSemS_noReq cfg hm) _ _
    (fun _ _ => rfl) _ po s ms

/-- The step of a module that spawns is `tstepT`, through the adapter's step, then the step's
deferred refusal. -/
example (cfg : SemCfg) (m : Module) (hm : m.spawns = true) (t : Tid) (c : TCtl) :
    (tprog cfg m).step t c =
      ((haveI : Who := Who.ofTid t; threadSemT cfg m).step t c >>= raiseDeferred) := by
  show tstep cfg m t c = _
  unfold tstep
  simp only [hm, ↓reduceIte]
  rw [tstepT_eq cfg m t c]

/-! ## What an external call holds is the process's

An argument an external call does not capture is held while the call runs (`envHold`), in the
held set every thread's environment steps read (`Reg.held`, docs: calls, "Pointers the environment
holds"): during `@hold`, whose callback spawns a thread and joins it, that thread's external call
`@w` may write `@S`, which `@hold` holds; once `@hold` has returned it cannot (`@S` is `internal`:
the environment cannot name it). -/

/-- The environment's answers of one thread (`Orc.env`). -/
def envAns (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- `runPool` with the main thread's environment answers `main` and every other thread's `child`. -/
def runPoolEnv (src : String) (main child : List Nat) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR {} m f []
        { thr := fun t => if t == Tid.root then envAns main else envAns child,
          sched := fun _ => 0 } with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-- `@cb` spawns `@t`, which calls `@w`, and joins it; `main` runs `body` then returns `@S`. -/
def heldThread (body : String) : String := s!"
@S = internal global i32 5
@T = global i64 0
declare void @hold(ptr captures(none), ptr)
declare void @w()
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @t(ptr %a) \{
  call void @w()
  ret ptr null
}
define void @cb() \{
  %r = call i32 @pthread_create(ptr @T, ptr null, ptr @t, ptr null)
  %id = load i64, ptr @T
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret void
}
define i32 @main() \{
{body}
  %v = load i32, ptr @S
  ret i32 %v
}"
-- During `@hold`: its candidates `@S` and `@T` (12 bytes), a callback (`5`) into `@cb` (`1`); the
-- thread's `@w` writes 9 on `@S`'s first byte (`2 * 9 + 1`), its first candidate.
#guard runPoolEnv (heldThread "  call void @hold(ptr @S, ptr @cb)")
  (List.replicate 12 0 ++ [5, 1]) [19] == "exit 9"
#guard runPoolEnv (heldThread "  call void @hold(ptr @S, ptr @cb)")
  (List.replicate 12 0 ++ [5, 1]) [] == "exit 5"
-- After `@hold` returned: `@w`'s only candidate is `@T`.
#guard runPoolEnv (heldThread "  call void @hold(ptr @S, ptr null)\n  call void @cb()") [] [19]
  == "exit 5"

/-- **A thread that ends inside an external call ends the call's holding**: `@t`'s `@hold` calls
back `@cb` with a pointer into `@S`, which it holds (`@S`'s 4 bytes, `@P`'s and `@T`'s 16, a callback
`5` into `@cb` `0`, a pointer into block 1 at offset 0); `@cb` stores it in `@P` and calls
`pthread_exit`. The stack's end is read as the end of every call on it, `@hold`'s included, so the
pointer's permissions are removed (`LangRef c46feed:3914-3917`) and `main`'s store through it after
the join is UB; a store to `@S` and a comparison of the pointer stay defined. The reading is the
frame's activation ending with its thread's (`Reg.dropThread`). -/
def exitInHold (access : String) : String := s!"
@S = internal global i32 5
@P = global ptr null
@T = global i64 0
declare void @hold(ptr captures(none), ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)
define void @cb(ptr %p) \{
  store ptr %p, ptr @P
  call void @pthread_exit(ptr null)
  unreachable
}
define ptr @t(ptr %a) \{
  call void @hold(ptr @S, ptr @cb)
  ret ptr null
}
define i32 @main() \{
  %r = call i32 @pthread_create(ptr @T, ptr null, ptr @t, ptr null)
  %id = load i64, ptr @T
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %q = load ptr, ptr @P
{access}
  ret i32 0
}"
/-- The worker's answers for `exitInHold`. -/
def exitInHoldAns : List Nat := List.replicate 20 0 ++ [5, 0, 1, 1, 0, 0, 0]
#guard runPoolEnv (exitInHold "  store i32 3, ptr %q") [] exitInHoldAns == "ub in 0"
#guard runPoolEnv (exitInHold "  store i32 3, ptr @S") [] exitInHoldAns == "exit 0"
#guard runPoolEnv (exitInHold "  %c = icmp eq ptr %q, null") [] exitInHoldAns == "exit 0"

/-! ## Address capture across threads (docs: pointers, "Address capture on definitions")

A `captures` restriction is bounded by the call, not by the thread that reads (`StG.liveActs`).
Over the interpreter's registry a live call of another thread restricts as the running thread's
does; an ended call whose exit the reader's clock has not seen restricts by its clause
(`Reg.unseenGoneBar`), so a parameter rooted for another attribute bars nothing. -/

/-- `@leak` stores its `captures` parameter in `@g` and, while it runs, a thread loads `@g`'s bytes
as `i64`. -/
def xLoadSrc (clause : String) (load := "  %a = load i64, ptr @g") : String := "
@g = global ptr null
@seen = global i64 0
define ptr @reader(ptr %arg) {
" ++ load ++ "
  store i64 %a, ptr @seen
  ret ptr null
}
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @leak(ptr " ++ clause ++ " %p) {
  %t = alloca i64
  store ptr %p, ptr @g
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @reader, ptr null)
  %tid = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  store ptr null, ptr @g
  ret void
}
define i32 @main() {
  %x = alloca i32
  call void @leak(ptr %x)
  ret i32 0
}"

/-- The run is refused where an address becomes an integer while the call runs. -/
def intRefusedIn (r : String) : Bool :=
  r.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (r.splitOn "made an integer while the call runs").length > 1

-- A live call of another thread keeps the address private from the integer load and from
-- `ptrtoint`, as the running thread's does (`StG.addrBarSet`, `StG.liveActs`).
#guard intRefusedIn (runPool (xLoadSrc "captures(none)"))
#guard intRefusedIn (runPool (xLoadSrc "captures(none)"
  "  %l = load ptr, ptr @g\n  %a = ptrtoint ptr %l to i64"))
#guard runPool (xLoadSrc "") == "exit 0"
#guard runPool (xLoadSrc "captures(address)") == "exit 0"

/-- `@publish`'s parameter is rooted (`nofree readonly`, as `-O2` infers them on a pointer it
stores) and published to a thread that converts it once `@publish` has ended, unordered with its
exit. -/
def goneSrc (clause : String) : String := "
@g = global ptr null
define void @publish(ptr nofree readonly " ++ clause ++ " %n) {
  store atomic ptr %n, ptr @g monotonic, align 8
  ret void
}
define ptr @worker(ptr %arg) {
  %q = load atomic ptr, ptr @g monotonic, align 8
  %a = ptrtoint ptr %q to i64
  %nz = icmp ne i64 %a, 0
  ret ptr null
}
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define i32 @main() {
  %x = alloca i32
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @publish(ptr %x)
  %tid = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 0
}"

-- A parameter rooted for `nofree readonly` bars nothing once its call ended, whatever the schedule.
#guard outcomes (goneSrc "") == ["exit 0"]
-- Under `captures(none)` the schedule that converts after the unseen exit is refused.
#guard (outcomes (goneSrc "captures(none)")).any intRefusedIn

end LLVM2Lean.Tests.IR.Concurrency.Thread
