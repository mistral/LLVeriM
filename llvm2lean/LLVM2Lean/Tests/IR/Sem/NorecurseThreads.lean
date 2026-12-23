import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# A function on two threads at once: the armed foreign read

A `norecurse` function "never occurs inside a cycle in the dynamic call graph" (`LangRef
c46feed:2520-2523`). Two activations of one function on two threads add no edge between them, so
they close no cycle, and each thread has its own stack of active functions (a child thread starts
with none, `StG.child`), so `enterActive` sees no cycle either. But GlobalOpt reads `norecurse` as
one activation at a time: it makes a global that one `norecurse` function accesses, and stores
before every load, a local of that function (`GlobalOpt.cpp:1482-1489` at `llvmorg-23.1.6`), which
the other thread's activation does not share. At `-O2` FunctionAttrs infers `norecurse` and
GlobalOpt runs again after the inliner, so a program written without the attribute, or with the
global's accesses in helpers, is changed as well.

So a read of a global's byte that the reader's live activation of a function wrote first, whose
last write is another thread's inside an activation of the same function, is `unsupported`
(`Reg.armedForeign`, `IR/Concurrency/Registry.lean`, section "Globals an activation wrote first";
docs: threads and GPU launches, "A global read across overlapping activations"):

* `c76` (`twoThreads`): `main` and a thread it creates each run the `norecurse` `@f`, which stores
  the thread's id to an internal global, waits until both threads have arrived, and loads the
  global back. The source's loads read the last store in the `seq_cst` order (exit 1), the build's
  each read their own (exit 2, `c76-norecurse-threads.globalopt.ll`). Every schedule ends
  `unsupported`: the thread whose store was overwritten reads the other thread's;
* `c77` (`inferred`): the same with no `norecurse` written;
* `c109a` (`inlined`): no global is localizable in the source (one is accessed by two helpers, the
  other's address is a call argument), but `-O2` inlines the helpers into `@f` and localizes both.

Not refused: an activation whose first access is a read (`counter`: an `atomicrmw` first), an
update as the other thread's write (`updater`: GlobalOpt never localizes a global with an
`atomicrmw` user), activations that do not overlap (`sequential`), a write by a function that is not active on the
reader's thread (`otherWriter`), and any access to a kept global (`keptArg`: its address passed to
`pthread_create`, `Module.locKept`). A global whose address is only stored stays refused
(`storedAddr`). A cycle that no stack holds, closed over time on one thread or
across two, also runs defined (`LLVM2Lean/Tests/IR/Sem/Pending.lean`, `overTime`, `c80`).

Run in the pool as the interpreter runs a module that spawns (`runPool`), under schedules that
switch threads every one, two and three steps, so that neither spins alone forever.
-/

namespace LLVM2Lean.Tests.IR.Sem.NorecurseThreads

open LLVM2Lean.Tests.IR.Concurrency.Thread

/-- The schedules: switch threads every one, two and three steps. -/
def scheds : List (Nat → Nat) := [fun n => n, fun n => n / 2, fun n => n / 3]

/-- The run of `src` under `sched` is refused as an armed foreign read (`Reg.locWhy`). -/
def refused (src : String) (sched : Nat → Nat) : Bool :=
  let r := runPool src sched
  r.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (r.splitOn "norecurse across threads").length > 1

/-- `c76`: two overlapping activations of the `norecurse` `@f`, one per thread. -/
def twoThreads : String := "
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline norecurse {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"

-- Refused under each schedule: the thread whose store was overwritten reads the other's.
#guard scheds.all (refused twoThreads)

/-- `c77`: `c76` with no `norecurse` written, which FunctionAttrs infers at `-O2`. -/
def inferred : String := twoThreads.replace " noinline norecurse {" " noinline {"

#guard scheds.all (refused inferred)

/-- `c109a`: the accesses of `@G1` are in two helpers, `@G2`'s address is passed to two functions;
`-O2` inlines them into `@f` and localizes both globals. -/
def inlined : String := "
@G1 = internal global i32 0
@G2 = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal void @put(i32 %v) {
  store atomic i32 %v, ptr @G1 seq_cst, align 4
  ret void
}
define internal i32 @get() {
  %v = load atomic i32, ptr @G1 seq_cst, align 4
  ret i32 %v
}
define void @store_to(ptr %p, i32 %v) {
  store atomic i32 %v, ptr %p seq_cst, align 4
  ret void
}
define i32 @load_from(ptr %p) {
  %v = load atomic i32, ptr %p seq_cst, align 4
  ret i32 %v
}
define internal i32 @f(i32 %id) noinline {
entry:
  call void @put(i32 %id)
  call void @store_to(ptr @G2, i32 %id)
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v1 = call i32 @get()
  %v2 = call i32 @load_from(ptr @G2)
  %o1 = icmp eq i32 %v1, %id
  %o2 = icmp eq i32 %v2, %id
  %a = and i1 %o1, %o2
  %r = zext i1 %a to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"

#guard scheds.all (refused inlined)

/-- A counter both threads add to first (`atomicrmw`, a read first): no activation is armed, and
each loads the sum. -/
def counter : String := "
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline norecurse {
entry:
  %g = atomicrmw add ptr @G, i32 %id seq_cst
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  ret i32 %v
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"

#guard scheds.all fun s => runPool counter s == "exit 6"

/-- `main`'s activation of `@f` stores the global first, then the thread's activation of `@f`
adds to it (`atomicrmw`, an update) and `main`'s loads the sum: the last write is an update, which
neither arms nor counts as the other thread's write (`WithReg.noteLoc`), as the claim reads it
(`Bind/LocViol.lean`). GlobalOpt localizes no global with an `atomicrmw` user
(`Transforms/Utils/GlobalStatus.cpp:183` at `llvmorg-23.1.6`). Before, `unsupported`. -/
def updater : String := "
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline norecurse {
entry:
  %first = icmp eq i32 %id, 1
  br i1 %first, label %store, label %wait
store:
  store atomic i32 1, ptr @G seq_cst, align 4
  %a = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  ret i32 %v
wait:
  %m = load atomic i32, ptr @arrive seq_cst, align 4
  %ready = icmp eq i32 %m, 1
  br i1 %ready, label %add, label %wait
add:
  %g = atomicrmw add ptr @G, i32 10 seq_cst
  %b = atomicrmw add ptr @arrive, i32 1 seq_cst
  ret i32 0
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"

#guard scheds.all fun s => runPool updater s == "exit 11"

/-- The same with the thread's update a plain store of `11`: the other thread's write in `@f`, so
`main`'s load is still refused. -/
def storer : String :=
  updater.replace "%g = atomicrmw add ptr @G, i32 10 seq_cst" "store atomic i32 11, ptr @G seq_cst, align 4"

#guard scheds.all (refused storer)

/-- `c76` with `@G`'s address passed to `pthread_create` as the thread's argument, which the
thread ignores: a counted use (`Module.locKept`), on which `GlobalStatus` gives up
(`Transforms/Utils/GlobalStatus.cpp:177-179` at `llvmorg-23.1.6`), so GlobalOpt leaves `@G` alone.
Its block is kept from the run's start (`Reg.locKept`) and no read of it is refused: the loads
read the last store in the `seq_cst` order, one thread its own, the other the other's (exit 1). -/
def keptArg : String := twoThreads.replace "ptr @t2, ptr null)" "ptr @t2, ptr @G)"

#guard (LLVM2Lean.Frontend.elaborateText keptArg).toOption.any (·.keptGlobals == [0, 1])
#guard scheds.all fun s => runPool keptArg s == "exit 1"

/-- `c76` with `@G`'s address stored to another global: not a counted use (SROA, mem2reg, GVN and
DSE remove such stores before GlobalOpt), so `@G` stays refused. -/
def storedAddr : String :=
  (twoThreads.replace "@res = global i32 0\n" "@res = global i32 0\n@slot = global ptr null\n").replace
    "  %t = alloca i64\n" "  %t = alloca i64\n  store ptr @G, ptr @slot\n"

#guard (LLVM2Lean.Frontend.elaborateText storedAddr).toOption.any (·.keptGlobals == [1])
#guard scheds.all (refused storedAddr)

/-- `@f` stores and loads the global on each thread, but `main`'s activation ends before the
thread starts: the activations never overlap, and each reads its own store. -/
def sequential : String := "
@G = internal global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline norecurse {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @f(i32 1)
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"

#guard scheds.all fun s => runPool sequential s == "exit 2"

/-- The thread's `@f` stores the global first, then `main`, which is not in `@f`, overwrites it
before the thread loads it: the write is not in an activation of `@f`, so the read is not
refused, and the thread reads `main`'s 7. -/
def otherWriter : String := "
@G = internal global i32 0
@step = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline norecurse {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  store atomic i32 1, ptr @step seq_cst, align 4
  br label %spin
spin:
  %s = load atomic i32, ptr @step seq_cst, align 4
  %go = icmp eq i32 %s, 2
  br i1 %go, label %done, label %spin
done:
  %v = load atomic i32, ptr @G seq_cst, align 4
  ret i32 %v
}
define ptr @w(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  br label %wait
wait:
  %s = load atomic i32, ptr @step seq_cst, align 4
  %ok = icmp eq i32 %s, 1
  br i1 %ok, label %write, label %wait
write:
  store atomic i32 7, ptr @G seq_cst, align 4
  store atomic i32 2, ptr @step seq_cst, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r = load i32, ptr @res
  ret i32 %r
}"

#guard scheds.all fun s => runPool otherWriter s == "exit 7"

end LLVM2Lean.Tests.IR.Sem.NorecurseThreads
