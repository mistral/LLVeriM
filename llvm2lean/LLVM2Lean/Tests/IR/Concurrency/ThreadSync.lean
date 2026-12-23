import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# Tests of the blocking primitives

(`LLVM2Lean/IR/Concurrency/ThreadLib.lean`, docs: threads and GPU launches, "Mutexes, condition
variables and one-time initialisation")

Mutexes, condition variables and the C++ guards of one-time initialisation, in `.ll` text, run in
the pool under schedules (`runPool`, `LLVM2Lean/Tests/IR/Concurrency/Thread.lean`): the race-free programs
have one outcome over every sampled schedule, the misuses POSIX leaves undefined are UB, and a
deadlock is the pool's stop with the main thread blocked (`stop`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.ThreadSync

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread

/-- A pseudo-random schedule from a seed (a multiplicative hash of the pool step). -/
def mixSched (seed : Nat) (n : Nat) : Nat := ((n + 1) * 2654435761 + seed * 40503) / 65536 % 13

/-- The outcomes of `src` over `outcomes`' schedules and `k` hashed ones, sorted, without
duplicates. -/
def sampled (src : String) (k : Nat := 24) : List String :=
  let rs := outcomes src ++ (List.range k).map fun s => runPool src (mixSched s)
  (rs.foldl (fun acc r => if acc.contains r then acc else r :: acc) []).mergeSort (· ≤ ·)

/-- The declarations the programs share. -/
def decls : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_mutex_init(ptr, ptr)
declare i32 @pthread_mutex_destroy(ptr)
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_trylock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
declare i32 @pthread_cond_init(ptr, ptr)
declare i32 @pthread_cond_destroy(ptr)
declare i32 @pthread_cond_wait(ptr, ptr)
declare i32 @pthread_cond_signal(ptr)
declare i32 @pthread_cond_broadcast(ptr)
declare i32 @__cxa_guard_acquire(ptr)
declare void @__cxa_guard_release(ptr)
declare void @__cxa_guard_abort(ptr)
"

/-! ## A mutex-protected counter -/

/-- Two threads add `1` twice each to `@g` under `@m` (each increment a load and a store), `main`
joins both and returns `@g`. Unprotected, an increment could be lost (`Thread.lean`, `race`). -/
def counter : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@g = global i32 0
define ptr @worker(ptr %arg) {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %v = load i32, ptr @g
  %v1 = add i32 %v, 1
  store i32 %v1, ptr @g
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  %c = call i32 @pthread_mutex_lock(ptr @m)
  %w = load i32, ptr @g
  %w1 = add i32 %w, 1
  store i32 %w1, ptr @g
  %d = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
  %t1 = alloca i64
  %t2 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @worker, ptr null)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @worker, ptr null)
  %i1 = load i64, ptr %t1
  %i2 = load i64, ptr %t2
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %j2 = call i32 @pthread_join(i64 %i2, ptr null)
  %v = load i32, ptr @g
  ret i32 %v
}"

#guard sampled counter == ["exit 4"]

/-! ## Misuses: UB, and `trylock` -/

/-- `main` takes `@m` twice: a recursive lock of a default mutex is UB. -/
def relock : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_lock(ptr @m)
  ret i32 0
}"

#guard runPool relock == "ub in 0"

/-- Unlocking a free mutex is UB. -/
def unlockFree : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard runPool unlockFree == "ub in 0"

/-- The same unlock and a wait without the mutex from a function whose `memory(...)` grants
`inaccessiblemem` and `errnomem` only (`other: none`): the objects' reads are reads under a right
`none`, which stay UB in the thread library (interim, docs: readings of LangRef, "Reads under a
memory(...) right none"), so that the protocols' POSIX UB on the value read is not hidden by an
`unsupported`. -/
def unlockFreeNone : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @f() memory(inaccessiblemem: readwrite, errnomem: readwrite) {
  %a = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 %a
}
define i32 @main() {
  %a = call i32 @f()
  ret i32 0
}"

#guard runPool unlockFreeNone == "ub in 0"

/-- The child unlocks the mutex `main` holds: UB in the child. -/
def unlockOther : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define ptr @worker(ptr %arg) {
  %a = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %i = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %i, ptr null)
  ret i32 0
}"

#guard runPool unlockOther == "ub in 1"

/-- `trylock`: the child's on the mutex `main` holds is `EBUSY` (16), `main`'s own after the
join is `0`, then the mutex is unlocked and destroyed: `16 · 10 + 0`. -/
def trylock : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@g = global i32 0
define ptr @worker(ptr %arg) {
  %a = call i32 @pthread_mutex_trylock(ptr @m)
  store i32 %a, ptr @g
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %i0 = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %i = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %i, ptr null)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  %c = call i32 @pthread_mutex_trylock(ptr @m)
  %d = call i32 @pthread_mutex_unlock(ptr @m)
  %e = call i32 @pthread_mutex_destroy(ptr @m)
  %v = load i32, ptr @g
  %v10 = mul i32 %v, 10
  %s = add i32 %v10, %c
  %s2 = add i32 %s, %e
  ret i32 %s2
}"

#guard sampled trylock == ["exit 160"]

/-- Destroying a locked mutex is UB; so is taking a destroyed one. -/
def destroyLocked : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_destroy(ptr @m)
  ret i32 0
}"

#guard runPool destroyLocked == "ub in 0"

def lockDestroyed : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %b = call i32 @pthread_mutex_destroy(ptr @m)
  %a = call i32 @pthread_mutex_lock(ptr @m)
  ret i32 0
}"

#guard runPool lockDestroyed == "ub in 0"

/-- A non-null attribute is `unsupported`. -/
def withAttr : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@at = global i32 0
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr @at)
  ret i32 0
}"

#guard (runPool withAttr).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-! ## A deadlock -/

/-- `main` holds `@m` and joins a child that takes it: on every schedule both block, and the pool
stops with `main` blocked. -/
def deadlock : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define ptr @worker(ptr %arg) {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %i = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %i, ptr null)
  ret i32 0
}"

#guard sampled deadlock == ["stop"]

/-! ## Condition variables -/

/-- A handshake: the child waits, under `@m`, for `@ready`, which `main` sets and signals; then
`main` waits for `@done`, which the child sets and signals back. The waits loop on their
predicate, as POSIX requires. `main` returns `@done + @ready`. -/
def handshake : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
@ready = global i32 0
@done = global i32 0
define ptr @worker(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m)
  br label %check
check:
  %r = load i32, ptr @ready
  %z = icmp eq i32 %r, 0
  br i1 %z, label %wait, label %go
wait:
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  br label %check
go:
  store i32 10, ptr @done
  %s = call i32 @pthread_cond_broadcast(ptr @cv)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %i0 = call i32 @pthread_cond_init(ptr @cv, ptr null)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @m)
  store i32 1, ptr @ready
  %s = call i32 @pthread_cond_signal(ptr @cv)
  br label %check
check:
  %d = load i32, ptr @done
  %z = icmp eq i32 %d, 0
  br i1 %z, label %wait, label %go
wait:
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  br label %check
go:
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  %i = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %i, ptr null)
  %e = call i32 @pthread_cond_destroy(ptr @cv)
  %rd = load i32, ptr @ready
  %v = add i32 %d, %rd
  %v2 = add i32 %v, %e
  ret i32 %v2
}"

#guard sampled handshake == ["exit 11"]

/-- Waiting on a condition without holding the mutex is UB (POSIX `pthread_cond_wait`). -/
def waitUnheld : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
define i32 @main() {
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  ret i32 0
}"

#guard runPool waitUnheld == "ub in 0"

def waitUnheldNone : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
define i32 @f() memory(inaccessiblemem: readwrite, errnomem: readwrite) {
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  ret i32 %w
}
define i32 @main() {
  %w = call i32 @f()
  ret i32 0
}"

#guard runPool waitUnheldNone == "ub in 0"

/-- One wait, with no signal and no loop: at the zero oracle the wait blocks for good (a
deadlock); at a thread oracle answering `1` it returns spuriously and `main` returns `7`. -/
def lonelyWait : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 7
}"

#guard runPool lonelyWait == "stop"

/-- Every thread's internal choices answer `1`; the schedule picks the first thread. -/
def onesOrc : POrc := { thr := fun _ => { Orc.zero with int := fun _ => 1 }, sched := fun _ => 0 }

/-- `runPool` at `onesOrc`. -/
def runPoolOnes (src : String) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads {} m f [] onesOrc with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

#guard runPoolOnes lonelyWait == "exit 7"

/-! ## One mutex per condition variable -/

/-- Two threads blocked at once in `pthread_cond_wait` on one condition with two different
mutexes: POSIX leaves this undefined (`pthread_cond_wait`, 2004 to 2024: "the effect of an attempt
by any thread to wait on that condition variable using a different mutex is undefined"). Each worker takes its own
mutex, flags it is about to wait, and waits; `main` waits for both flags, then takes both mutexes,
which it can only get once both workers released them inside the wait: at that point both wait.
The second waiter to count itself finds the condition bound to the other's mutex: UB on every
sampled schedule. -/
def twoMutexes : String := decls ++ "
@c = global [48 x i8] zeroinitializer, align 8
@m1 = global [40 x i8] zeroinitializer, align 8
@m2 = global [40 x i8] zeroinitializer, align 8
@f1 = global i32 0
@f2 = global i32 0
define ptr @w1(ptr %arg) {
  %a = call i32 @pthread_mutex_lock(ptr @m1)
  store atomic i32 1, ptr @f1 seq_cst, align 4
  %b = call i32 @pthread_cond_wait(ptr @c, ptr @m1)
  %d = call i32 @pthread_mutex_unlock(ptr @m1)
  ret ptr null
}
define ptr @w2(ptr %arg) {
  %a = call i32 @pthread_mutex_lock(ptr @m2)
  store atomic i32 1, ptr @f2 seq_cst, align 4
  %b = call i32 @pthread_cond_wait(ptr @c, ptr @m2)
  %d = call i32 @pthread_mutex_unlock(ptr @m2)
  ret ptr null
}
define i32 @main() {
entry:
  %t1 = alloca i64
  %t2 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @w1, ptr null)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @w2, ptr null)
  br label %spin
spin:
  %x1 = load atomic i32, ptr @f1 seq_cst, align 4
  %x2 = load atomic i32, ptr @f2 seq_cst, align 4
  %x = and i32 %x1, %x2
  %ok = icmp eq i32 %x, 1
  br i1 %ok, label %go, label %spin
go:
  %l1 = call i32 @pthread_mutex_lock(ptr @m1)
  %l2 = call i32 @pthread_mutex_lock(ptr @m2)
  %bc = call i32 @pthread_cond_broadcast(ptr @c)
  %u1 = call i32 @pthread_mutex_unlock(ptr @m1)
  %u2 = call i32 @pthread_mutex_unlock(ptr @m2)
  %i1 = load i64, ptr %t1
  %i2 = load i64, ptr %t2
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %j2 = call i32 @pthread_join(i64 %i2, ptr null)
  ret i32 5
}"

#guard (sampled twoMutexes).all fun r => r == "ub in 1" || r == "ub in 2"
#guard !(sampled twoMutexes).isEmpty

/-- The binding ends when the wait returns: one condition used with `@m1`, then, once that wait has
returned, with `@m2` (`main` joins the first waiter before starting the second), and two waiters
at once with the same mutex. Defined on every sampled schedule: `main` returns `3`. -/
def rebind : String := decls ++ "
@c = global [48 x i8] zeroinitializer, align 8
@m1 = global [40 x i8] zeroinitializer, align 8
@m2 = global [40 x i8] zeroinitializer, align 8
@go1 = global i32 0
@go2 = global i32 0
@n = global i32 0
define ptr @w1(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m1)
  br label %check
check:
  %g = load i32, ptr @go1
  %z = icmp eq i32 %g, 0
  br i1 %z, label %wait, label %out
wait:
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m1)
  br label %check
out:
  %v = load i32, ptr @n
  %v1 = add i32 %v, 1
  store i32 %v1, ptr @n
  %b = call i32 @pthread_mutex_unlock(ptr @m1)
  ret ptr null
}
define ptr @w2(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m2)
  br label %check
check:
  %g = load i32, ptr @go2
  %z = icmp eq i32 %g, 0
  br i1 %z, label %wait, label %out
wait:
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m2)
  br label %check
out:
  %v = load i32, ptr @n
  %v1 = add i32 %v, 1
  store i32 %v1, ptr @n
  %b = call i32 @pthread_mutex_unlock(ptr @m2)
  ret ptr null
}
define i32 @main() {
  %t1 = alloca i64
  %t2 = alloca i64
  %t3 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @w1, ptr null)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @w1, ptr null)
  %l1 = call i32 @pthread_mutex_lock(ptr @m1)
  store i32 1, ptr @go1
  %b1 = call i32 @pthread_cond_broadcast(ptr @c)
  %u1 = call i32 @pthread_mutex_unlock(ptr @m1)
  %i1 = load i64, ptr %t1
  %i2 = load i64, ptr %t2
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %j2 = call i32 @pthread_join(i64 %i2, ptr null)
  %r3 = call i32 @pthread_create(ptr %t3, ptr null, ptr @w2, ptr null)
  %l2 = call i32 @pthread_mutex_lock(ptr @m2)
  store i32 1, ptr @go2
  %b2 = call i32 @pthread_cond_signal(ptr @c)
  %u2 = call i32 @pthread_mutex_unlock(ptr @m2)
  %i3 = load i64, ptr %t3
  %j3 = call i32 @pthread_join(i64 %i3, ptr null)
  %v = load i32, ptr @n
  ret i32 %v
}"

#guard sampled rebind == ["exit 3"]

/-! ## Destroying or initialising an object a condition wait uses

A worker takes `@m`, sets `@f` and waits on `@cv` with no predicate; nothing signals it, so it
stays blocked. `main` waits for `@f`, then takes `@m`, which it can only get once the worker has
released it inside the wait. -/

/-- The worker and `main`'s wait for it, then `body` in `main`. -/
def inWait (body : String) : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
@f = global i32 0
define ptr @worker(ptr %arg) {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  store atomic i32 1, ptr @f seq_cst, align 4
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %x = load atomic i32, ptr @f seq_cst, align 4
  %ok = icmp eq i32 %x, 1
  br i1 %ok, label %go, label %spin
go:
  %l = call i32 @pthread_mutex_lock(ptr @m)
" ++ body ++ "
}"

/-- Destroying the mutex the wait uses is UB (POSIX `pthread_mutex_destroy`: "a mutex that is
being used in a pthread_cond_timedwait() or pthread_cond_wait() call by another thread"): the
mutex's count of users is `1`, on every sampled schedule, though the waiter never wakes. -/
def destroyMutexInWait : String := inWait "
  %u = call i32 @pthread_mutex_unlock(ptr @m)
  %d = call i32 @pthread_mutex_destroy(ptr @m)
  ret i32 0"

#guard sampled destroyMutexInWait == ["ub in 0"]

/-- Destroying the condition variable the worker is blocked on is UB (POSIX `pthread_cond_destroy`:
"Attempting to destroy a condition variable upon which other threads are currently blocked results
in undefined behavior"): its count of waiters is `1` and the counter still equals the value its
wait began at. On a sampled oracle where the worker woke spuriously, it is no longer blocked and the
destruction is `unsupported`, never UB. -/
def destroyCondInWait : String := inWait "
  %u = call i32 @pthread_mutex_unlock(ptr @m)
  %d = call i32 @pthread_cond_destroy(ptr @cv)
  ret i32 0"

#guard (sampled destroyCondInWait).contains "ub in 0"
#guard (sampled destroyCondInWait).all fun v =>
  v == "ub in 0" || v.startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-- Initialising the mutex the wait uses: UB at the initialisation, in `main` (POSIX
`pthread_mutex_init`: "Attempting to initialize an already initialized mutex results in undefined
behavior"), the mutex registered at the worker's first lock (`Reg.objs`). Without the registry
(`runPoolMem`) it is UB only later, in the worker, which retakes the mutex after the signal and
finds its count of users `0`. -/
def initMutexInWait : String := inWait "
  %u = call i32 @pthread_mutex_unlock(ptr @m)
  %i = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %s = call i32 @pthread_cond_signal(ptr @cv)
  %tid = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 0"

#guard sampled initMutexInWait == ["ub in 0"]

/-- Initialising a mutex `main` holds: UB at the initialisation (the registry's); without the
registry, at `main`'s unlock, whose word is no longer its owner word. -/
def initHeld : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %i = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard runPool initHeld == "ub in 0"

/-- A mutex and a condition variable in `malloc`ed memory, initialised, used and destroyed, then
initialised and used again: defined (`main` returns `0`). -/
def reinitAfterDestroy : String := decls ++ "
declare ptr @malloc(i64)
define i32 @main() {
  %m = call ptr @malloc(i64 40)
  %c = call ptr @malloc(i64 48)
  %i1 = call i32 @pthread_mutex_init(ptr %m, ptr null)
  %j1 = call i32 @pthread_cond_init(ptr %c, ptr null)
  %a1 = call i32 @pthread_mutex_lock(ptr %m)
  %s1 = call i32 @pthread_cond_signal(ptr %c)
  %b1 = call i32 @pthread_mutex_unlock(ptr %m)
  %d1 = call i32 @pthread_mutex_destroy(ptr %m)
  %e1 = call i32 @pthread_cond_destroy(ptr %c)
  %i2 = call i32 @pthread_mutex_init(ptr %m, ptr null)
  %j2 = call i32 @pthread_cond_init(ptr %c, ptr null)
  %a2 = call i32 @pthread_mutex_lock(ptr %m)
  %s2 = call i32 @pthread_cond_broadcast(ptr %c)
  %b2 = call i32 @pthread_mutex_unlock(ptr %m)
  %d2 = call i32 @pthread_mutex_destroy(ptr %m)
  %e2 = call i32 @pthread_cond_destroy(ptr %c)
  %r = or i32 %d1, %e1
  %r2 = or i32 %r, %d2
  %r3 = or i32 %r2, %e2
  ret i32 %r3
}"

#guard runPool reinitAfterDestroy == "exit 0"

/-! ## `pthread_create` may fail -/

/-- `pthread_create` fails when the creating thread's oracle answers `1` (as an allocation
does): it returns `EAGAIN` (11), starts no thread and leaves an unspecified value at `t` (POSIX:
"the contents of the location referenced by thread are undefined"; here the oracle's).
`main` returns `r · 1000 + @g · 100`: `11000` at the oracle answering `1`, `0` at the zero oracle,
where the creation succeeds and `main` reads `@g` before the child runs. -/
def createFails : String := decls ++ "
@g = global i32 0
define ptr @worker(ptr %arg) {
  store i32 1, ptr @g
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  store i64 77, ptr %t
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %r1000 = mul i32 %r, 1000
  %gv = load i32, ptr @g
  %gv100 = mul i32 %gv, 100
  %w = add i32 %r1000, %gv100
  ret i32 %w
}"

#guard runPoolOnes createFails == "exit 11000"
#guard runPool createFails == "exit 0"

/-- The same creation inside a `nosync` function: a failing `pthread_create` makes no thread and
no *synchronizes-with* edge, so it is defined (`11000`); a successful one is UB (`threadNosync`). -/
def createFailsNosync : String := decls ++ "
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @spawnIt(ptr %t) nosync {
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  ret i32 %r
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @spawnIt(ptr %t)
  %r1000 = mul i32 %r, 1000
  ret i32 %r1000
}"

#guard runPoolOnes createFailsNosync == "exit 11000"
#guard runPool createFailsNosync == "ub in 0"

/-- A start routine that is no function (a global variable): a failing `pthread_create` never calls
it, so it is defined (`11000`); a successful one is UB. -/
def createFailsData : String := decls ++ "
@a = global [64 x i8] zeroinitializer
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @a, ptr null)
  %r1000 = mul i32 %r, 1000
  ret i32 %r1000
}"

#guard runPoolOnes createFailsData == "exit 11000"
#guard runPool createFailsData == "ub in 0"

/-! ## `nosync` on a mutex, condition or guard call

A call that may synchronise (`ThreadFn.maySync`) under `nosync`, the call's own or a calling
function's, in a module that may run another thread, is `unsupported` (`syncPending`): it
synchronises with another thread only if that thread released the object last, or acquires it
next. The UB its step decides comes first. -/

/-- `@crit`, `nosync` or not, runs `body` on the mutex `@m`, the condition variable `@c` and the
guard `@guard`; `main` calls it. The declarations are `pre`: `decls` declares `pthread_create`, so
the module may run another thread. -/
def nosyncCrit (ns : Bool) (body : String) (pre : String := decls) : String := pre ++ "
@m = global [40 x i8] zeroinitializer, align 8
@c = global [48 x i8] zeroinitializer, align 8
@guard = global i64 0, align 8
define void @crit() " ++ (if ns then "nosync " else "") ++ "{
" ++ body ++ "
  ret void
}
define i32 @main() {
  call void @crit()
  ret i32 0
}"

/-- The outcome of a run that stops at `f`'s call under `nosync`, in the main thread. -/
def nosyncStop (f : ThreadFn) : String :=
  "LLVM2Lean.IR.Outcome.unsupported\n  " ++ (syncNosyncWhy f).quote ++ " in 0"

/-- A lock and an unlock of `@m`. -/
def lockUnlock : String := "
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_unlock(ptr @m)"

#guard runPool (nosyncCrit true lockUnlock) == nosyncStop .mutexLock
#guard runPool (nosyncCrit false lockUnlock) == "exit 0"
-- the call site's `nosync`, in a function without it
#guard runPool (nosyncCrit false "
  %a = call i32 @pthread_mutex_lock(ptr @m) nosync
  %b = call i32 @pthread_mutex_unlock(ptr @m)") == nosyncStop .mutexLock
-- an unlock of a mutex the thread does not hold: its UB comes first
#guard runPool (nosyncCrit true "
  %b = call i32 @pthread_mutex_unlock(ptr @m)") == "ub in 0"

/-- A signal of `@c`, with no waiter. -/
def signal : String := "
  %s = call i32 @pthread_cond_signal(ptr @c)"

#guard runPool (nosyncCrit true signal) == nosyncStop .condSignal
#guard runPool (nosyncCrit false signal) == "exit 0"

/-- `@guard`'s one-time initialisation: acquired, then released. -/
def guardOnce : String := "
  %a = call i32 @__cxa_guard_acquire(ptr @guard)
  call void @__cxa_guard_release(ptr @guard)"

#guard runPool (nosyncCrit true guardOnce) == nosyncStop .guardAcquire
#guard runPool (nosyncCrit false guardOnce) == "exit 0"

/-- Declarations of a module that does not spawn: the mutex's, and `ext`'s when `ext` holds, an
external function the environment runs, which may start a thread of its own
(`Module.mayRunThreads`). -/
def lockDecls (ext : Bool) : String := "
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
" ++ if ext then "declare void @ext()\n" else ""

-- `unsupported` at once, there being no deferred refusal (`Module.defers`)
#guard runPool (nosyncCrit true lockUnlock (lockDecls true)) == nosyncStop .mutexLock
-- no other thread: nothing to synchronise with
#guard runPool (nosyncCrit true lockUnlock (lockDecls false)) == "ret 0"

/-! ## `memory(...)` on a mutex call

The objects' accesses are judged one by one (`syncAcc`): a write the call's `argmem` excludes is UB
where the access writes, whatever `memory(...)`'s shape. -/

/-- `main` locks `@m` itself, then calls `fn` on it under `memory(argmem: read, errnomem:
readwrite)`, and returns its status. -/
def mutexUnder (fn : String) : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %l = call i32 @pthread_mutex_lock(ptr @m)
  %r = call i32 @" ++ fn ++ "(ptr @m) memory(argmem: read, errnomem: readwrite)
  ret i32 %r
}"

-- `trylock` of the mutex held fails its compare-exchange, which writes nothing: `EBUSY`, defined.
#guard runPool (mutexUnder "pthread_mutex_trylock") == "exit 16"
-- `unlock` writes the lock word: UB.
#guard runPool (mutexUnder "pthread_mutex_unlock") == "ub in 0"

/-! ## One-time initialisation (`__cxa_guard_*`) -/

/-- A function-local static as `clang++` compiles it: an `acquire` load of the guard's first byte,
and on zero `__cxa_guard_acquire`, the initialiser (here: count the initialisations in `@inits`)
and `__cxa_guard_release`. Two threads and `main` call `@get`; the initialiser runs once on every
schedule: `main` returns `@inits · 10 + @v`. -/
def guard : String := decls ++ "
@guard = global i64 0, align 8
@v = global i32 0
@inits = global i32 0
define i32 @get() {
entry:
  %g = load atomic i8, ptr @guard acquire, align 8
  %z = icmp eq i8 %g, 0
  br i1 %z, label %slow, label %done
slow:
  %a = call i32 @__cxa_guard_acquire(ptr @guard)
  %c = icmp ne i32 %a, 0
  br i1 %c, label %init, label %done
init:
  %n = load i32, ptr @inits
  %n1 = add i32 %n, 1
  store i32 %n1, ptr @inits
  store i32 3, ptr @v
  call void @__cxa_guard_release(ptr @guard)
  br label %done
done:
  %r = load i32, ptr @v
  ret i32 %r
}
define ptr @worker(ptr %arg) {
  %r = call i32 @get()
  ret ptr null
}
define i32 @main() {
  %t1 = alloca i64
  %t2 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @worker, ptr null)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @worker, ptr null)
  %r = call i32 @get()
  %i1 = load i64, ptr %t1
  %i2 = load i64, ptr %t2
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %j2 = call i32 @pthread_join(i64 %i2, ptr null)
  %n = load i32, ptr @inits
  %n10 = mul i32 %n, 10
  %s = add i32 %n10, %r
  ret i32 %s
}"

#guard sampled guard == ["exit 13"]

/-- An initialiser that aborts (`__cxa_guard_abort`) the first time: the next caller initialises.
`main` aborts, then calls again: two attempts, one initialisation. -/
def guardAbort : String := decls ++ "
@guard = global i64 0, align 8
define i32 @main() {
  %a = call i32 @__cxa_guard_acquire(ptr @guard)
  call void @__cxa_guard_abort(ptr @guard)
  %b = call i32 @__cxa_guard_acquire(ptr @guard)
  call void @__cxa_guard_release(ptr @guard)
  %c = call i32 @__cxa_guard_acquire(ptr @guard)
  %ab = mul i32 %a, 100
  %bb = mul i32 %b, 10
  %s = add i32 %ab, %bb
  %s2 = add i32 %s, %c
  ret i32 %s2
}"

#guard runPool guardAbort == "exit 110"

/-- A recursive initialisation of a function-local static, as `clang++` compiles it: C++20
[stmt.dcl]/4 (C++23 [stmt.dcl]/3) makes re-entering the declaration during its initialisation undefined. The second
`__cxa_guard_acquire` meets the thread's own claim: UB, not a thread blocked on itself for good (a
defined stop). `depth`: the depth at which `@get` stops recursing
(`1`: the initialiser calls `@get` once more). -/
def recInitBody (depth : Nat) : String := "
@guard = global i64 0, align 8
@v = global i32 0
define i32 @get(i32 %depth) {
entry:
  %d = load atomic i8, ptr @guard acquire, align 8
  %z = icmp eq i8 %d, 0
  br i1 %z, label %slow, label %done
slow:
  %a = call i32 @__cxa_guard_acquire(ptr @guard)
  %n = icmp ne i32 %a, 0
  br i1 %n, label %init, label %done
init:
  %again = icmp ult i32 %depth, " ++ toString depth ++ "
  br i1 %again, label %rec, label %rel
rec:
  %r = call i32 @get(i32 1)
  br label %rel
rel:
  store i32 7, ptr @v
  call void @__cxa_guard_release(ptr @guard)
  br label %done
done:
  %x = load i32, ptr @v
  ret i32 %x
}
define i32 @main() {
  %x = call i32 @get(i32 0)
  ret i32 %x
}"

def recInit : String := decls ++ recInitBody 1

#guard runPool recInit == "ub in 0"

/-- The same without `pthread_create`, the declarations of a single-threaded C++ program: the
module runs one sequential thread (`sstep`), with the same UB; and its initialisation without the
recursion returns as the sequential run does (`ret 7`, not the process's `exit`). -/
def guardDecls : String := "
declare i32 @__cxa_guard_acquire(ptr)
declare void @__cxa_guard_release(ptr)
declare void @__cxa_guard_abort(ptr)
"

#guard runPool (guardDecls ++ recInitBody 1) == "ub in 0"
#guard runPool (guardDecls ++ recInitBody 0) == "ret 7"

end LLVM2Lean.Tests.IR.Concurrency.ThreadSync
