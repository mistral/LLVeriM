import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# Cross-thread activation limits: T1–T5 at LangRef's verdicts (`xthread/README.md`)

The programs of this directory, run in the pool over the registry of live rooted activations
(`runThreadsR`, `IR/Concurrency/ThreadReg.lean`, docs: threads and GPU launches, "Activations across
threads") under sampled schedules: an activation's `noalias`, `nofreeobj` and parameter `nofree`
limits bind the other threads' accesses and frees while it is live, a `captures` root of another
thread's live call is live, and the pointers the environment holds are one set for the process
(`Reg.held`). Each program gives LangRef's verdict on every sampled schedule. Each runs with the
configuration its header names (`noaliasExact` for T1 and T2, as the default configuration does;
`SemCfg.relaxed` does not check `noalias`, docs: attributes and operand bundles, "noalias as a
caller assumption").

Then the same programs over the whole memory without the registry (`runThreads`), where each
thread judges by its own activations only: the verdicts the registry changed. Then the same
accesses on the calling thread, which the sequential semantics judges as the targets say (the
controls). Last, a pointer based on another thread's live argument passed through a call or a
start routine whose parameter gets a root, and an alloca another thread's `nofreeobj` call holds:
ended by `llvm.stackrestore`, `llvm.lifetime.end` or a frame's return (not a free, defined), or by
`pthread_exit` (a free, UB). Then a `nofree` free of, and a `memory(none)` read of, a
block the worker made (`unsupported` over the registry, `HeapReg.othersBlock`), and a free under an
exact `noalias` parameter after a read through it (`Act.forbidsFree`). Last, the poison of an
`initializes` parameter at a return, judged as a store through the argument on both threads
(`checkFinalize`), but not by the returning activation itself, and `unsupported` where a limit forbids
writing the argument (`StG.exitAt`), and the `dead_on_*` poison, which
only the activations entered later judge (a known gap).

Lake does not track the `.ll` files (`include_str`): touch this file after editing one.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Xthread

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread

/-- Parse, elaborate, check and run `main` of `src` in the pool under configuration `cfg` and
schedule `sched`, every thread at the zero oracle (as `runPool`, with a configuration). -/
def runCfg (cfg : SemCfg) (src : String) (sched : Nat → Nat) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR cfg m f [] (porc sched) with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-- `runCfg` over the whole memory without the registry (`runThreads`): each thread judges an
access, a free and a root's liveness by its own activations, and holds its own copy of the pointers
the environment holds. -/
def runCfgMem (cfg : SemCfg) (src : String) (sched : Nat → Nat) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads cfg m f [] (porc sched) with
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-- `runCfg`, with UB's message (the rule `Outcome.ub` names, which `describe` drops) in place of
`ub in i`. -/
def runCfgWhy (cfg : SemCfg) (src : String) (sched : Nat → Nat) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR cfg m f [] (porc sched) with
    | .ret _ (.error (_, .err (.ub why)), _) => why
    | .ret l (r, k) => describe l r k
    | .div _ => "diverges"

/-- A pseudo-random schedule from a seed (a multiplicative hash of the pool step). -/
def mixSched (seed : Nat) (n : Nat) : Nat := ((n + 1) * 2654435761 + seed * 40503) / 65536 % 13

/-- The sampled schedules: one thread (`main` first, or the worker first) for `k` pool steps, then
round robin, which ends every handshake of these programs; and twelve hashed ones. -/
def scheds : List (Nat → Nat) :=
  (List.range 30).map (fun k n => if n < k then 0 else n) ++
  (List.range 30).map (fun k n => if n < k then 1 else n) ++ (List.range 12).map mixSched

/-- The verdicts of `src` under `cfg` over the sampled schedules, sorted, without duplicates. -/
def verdicts (cfg : SemCfg) (src : String) : List String :=
  let rs := scheds.map (runCfg cfg src)
  (rs.foldl (fun acc r => if acc.contains r then acc else r :: acc) []).mergeSort (· ≤ ·)

/-- The same without the registry (`runCfgMem`). -/
def verdictsMem (cfg : SemCfg) (src : String) : List String :=
  let rs := scheds.map (runCfgMem cfg src)
  (rs.foldl (fun acc r => if acc.contains r then acc else r :: acc) []).mergeSort (· ≤ ·)

/-- The configuration with the exact `noalias` check. -/
def exact : SemCfg := { noaliasExact := true }

/-! ## The programs, at LangRef's verdicts -/

-- T1: another thread's store during a `noalias` call, to a byte the call modified through the
-- parameter: UB in the storing thread (`LangRef c46feed:1523-1527`).
#guard verdicts exact (include_str "t1_noalias_during.ll") == ["ub in 1"]
-- T2: the same store after the call returned: defined ("function exit happens-before them").
#guard verdicts exact (include_str "t2_noalias_after.ll") == ["exit 2"]
-- T3: another thread's store through a `captures(none)` argument during the call: defined, the
-- call is live (`LangRef c46feed:3908-3918`).
#guard verdicts {} (include_str "t3_captures_during.ll") == ["exit 3"]
-- T3b: the same store after the call returned: UB.
#guard verdicts {} (include_str "t3b_captures_after.ll") == ["ub in 1"]
-- T4: another thread frees a `nofreeobj` argument's object during the call: UB
-- (`LangRef c46feed:1594-1606`).
#guard verdicts {} (include_str "t4_nofreeobj_during.ll") == ["ub in 1"]
-- The UB names `nofreeobj`, the rule the free breaks (`StG.freeWhy`).
#guard scheds.all fun s => runCfgWhy {} (include_str "t4_nofreeobj_during.ll") s ==
  "nofreeobj: an object freed while another thread's call holds it"
-- T4b: the same free after the call returned: defined.
#guard verdicts {} (include_str "t4b_nofreeobj_after.ll") == ["exit 0"]
-- T5: another thread's external call that may write, after the environment got a `captures(none)`
-- pointer from a call that has returned: the held pointers are shared over the registry, but the
-- environment, judged as legal LLVM code, does not access through a copy whose `captures` right
-- ended (`heldUsable`, `capturesRevoked`; LangRef c46feed:3909-3917, 3922-3932): defined. Until
-- 0.3.0 the access was judged through that copy, `unsupported` in the worker (`envApproxWhy?`).
#guard verdicts {} (include_str "t5_envheld_shared.ll") == ["exit 0"]

/-! ## Without the registry: what it changed

Each thread judges by its own activations and holds its own copy of the environment's pointers:
T1 and T4 miss their UB, T5 its `unsupported`, T3 has a false one. The programs whose verdict does not depend on
another thread's live call (T2, T3b, T4b) give the same verdicts. -/

#guard verdictsMem exact (include_str "t1_noalias_during.ll") == ["exit 2"]
#guard verdictsMem exact (include_str "t2_noalias_after.ll") == ["exit 2"]
#guard verdictsMem {} (include_str "t3_captures_during.ll") == ["ub in 1"]
#guard verdictsMem {} (include_str "t3b_captures_after.ll") == ["ub in 1"]
#guard verdictsMem {} (include_str "t4_nofreeobj_during.ll") == ["exit 0"]
#guard verdictsMem {} (include_str "t4b_nofreeobj_after.ll") == ["exit 0"]
#guard verdictsMem {} (include_str "t5_envheld_shared.ll") == ["exit 0"]

/-! ## Controls: the same accesses on the calling thread -/

/-- T1's store through `@g` made by `f` itself, after its store through `%p`. -/
def c1 : String := "
@g = global i32 0
define void @f(ptr noalias %p) {
  store i32 1, ptr %p, align 4
  store i32 2, ptr @g, align 4
  ret void
}
define i32 @main() {
  call void @f(ptr @g)
  %v = load i32, ptr @g
  ret i32 %v
}"

-- UB with the exact check, defined without it (`SemCfg.relaxed`, docs: attributes and operand
-- bundles, "noalias as a caller assumption").
#guard runCfg exact c1 (fun _ => 0) == "ub in 0"
#guard runCfg SemCfg.relaxed c1 (fun _ => 0) == "ret 2"

/-- T3's store through the captured pointer, made by `f` itself while it runs. -/
def c3 : String := "
@g = global i32 0
@slot = global ptr null
define void @f(ptr captures(none) %p) {
  store ptr %p, ptr @slot, align 8
  %q = load ptr, ptr @slot, align 8
  store i32 3, ptr %q, align 4
  ret void
}
define i32 @main() {
  call void @f(ptr @g)
  %v = load i32, ptr @g
  ret i32 %v
}"

#guard runCfg {} c3 (fun _ => 0) == "ret 3"

/-- T4's free, made by `f` itself through a pointer not based on its parameter. -/
def c4 : String := "
@obj = global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofreeobj %p) {
  %q = load ptr, ptr @obj, align 8
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  call void @f(ptr %m)
  ret i32 0
}"

#guard runCfg {} c4 (fun _ => 0) == "ub in 0"

/-- T5's external call, made by `main` after `f` returned. -/
def c5 : String := "
@g = global i32 0
declare void @keep(ptr)
declare void @touch()
define void @f(ptr captures(none) %p) {
  call void @keep(ptr %p)
  ret void
}
define i32 @main() {
  call void @f(ptr @g)
  call void @touch()
  ret i32 0
}"

-- Defined, as over the registry.
#guard runCfg {} c5 (fun _ => 0) == "ret 0"

/-! ## Across a call or spawn boundary, and a stack restore

A pointer based on another thread's live parameter keeps its root through a call or a start routine
whose parameter gets one (`Ptr.pruneRoots` over every thread's live activations, `bindRoots`). A
stack end leaves its blocks dead and is not a free (LangRef marks the object dead,
`LangRef c46feed:24666-24668`): `llvm.stackrestore`, `llvm.lifetime.end` and a frame's return are
not judged against another thread's `nofreeobj` call; `pthread_exit`, which frees the thread's
stack, is (`checkStackFree`, `freeThreadStack`). -/

/-- `main`'s `f(ptr nofree %p)` publishes `%p`; the worker frees it through a callee `g` whose
parameter gets a root (`captures(none)`), then releases `f`, which returns: the free, based on the
argument, happens before the return (UB, `LangRef c46feed:1579-1590`). -/
def nofreeViaCall : String := "
@slot = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofree %p) {
entry:
  store ptr %p, ptr @slot, align 8
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define void @g(ptr captures(none) %x) {
  call void @free(ptr %x)
  ret void
}
define ptr @worker(ptr %arg) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  %q = load ptr, ptr @slot, align 8
  call void @g(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

/-- The control: the worker frees `%q` directly. -/
def nofreeDirect : String :=
  nofreeViaCall.replace "  call void @g(ptr %q)\n" "  call void @free(ptr %q)\n"

/-- `main`'s `f(ptr noalias %p)` stores through `%p` and publishes it; the worker stores through
it inside a callee `h` whose parameter gets a root: based on `%p`, defined (`LangRef
c46feed:1523-1527`). -/

def noaliasViaCall : String := "
@g = global i32 0
@slot = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @f(ptr noalias %p) {
entry:
  store i32 1, ptr %p, align 4
  store ptr %p, ptr @slot, align 8
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define void @h(ptr captures(none) %x) {
  store i32 2, ptr %x, align 4
  ret void
}
define ptr @worker(ptr %arg) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  %q = load ptr, ptr @slot, align 8
  call void @h(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr @g)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @g
  ret i32 %v
}"

/-- The control: the worker stores through `%q` directly. -/
def noaliasDirect : String :=
  noaliasViaCall.replace "  call void @h(ptr %q)\n" "  store i32 2, ptr %q, align 4\n"

/-- The worker publishes an alloca made after a `stacksave`; `main`'s `g(ptr nofreeobj %p)` holds
it; the worker pops it with `llvm.stackrestore` while `g` runs: defined, the restore leaving the
alloca dead (`LangRef c46feed:15559-15562`), which is not a free (`LangRef c46feed:1594-1606`). -/
def stackrestoreObj : String := "
@slot = global ptr null
@start = global i32 0
@in = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
define void @g(ptr nofreeobj %p) {
entry:
  store atomic i32 1, ptr @in release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define ptr @worker(ptr %arg) {
entry:
  %sp = call ptr @llvm.stacksave.p0()
  %x = alloca i32, align 4
  store ptr %x, ptr @slot, align 8
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %i = load atomic i32, ptr @in acquire, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %spin, label %go
go:
  call void @llvm.stackrestore.p0(ptr %sp)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %wait
wait:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %wait, label %go
go:
  %y = load ptr, ptr @slot, align 8
  call void @g(ptr %y)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

/-- The alloca is in a helper frame that the worker pops by returning while `g` runs: defined, as
the restore. -/
def framePopObj : String := "
@slot = global ptr null
@start = global i32 0
@in = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @g(ptr nofreeobj %p) {
entry:
  store atomic i32 1, ptr @in release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define void @hold() {
entry:
  %x = alloca i32, align 4
  store ptr %x, ptr @slot, align 8
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %i = load atomic i32, ptr @in acquire, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %spin, label %go
go:
  ret void
}
define ptr @worker(ptr %arg) {
  call void @hold()
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %wait
wait:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %wait, label %go
go:
  %y = load ptr, ptr @slot, align 8
  call void @g(ptr %y)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

/-- The worker ends the alloca's lifetime with `llvm.lifetime.end` while `g` runs: defined, as the
restore. -/
def lifetimeEndObj : String :=
  (stackrestoreObj.replace "declare void @llvm.stackrestore.p0(ptr)"
      "declare void @llvm.stackrestore.p0(ptr)\ndeclare void @llvm.lifetime.end.p0(ptr)").replace
    "  call void @llvm.stackrestore.p0(ptr %sp)" "  call void @llvm.lifetime.end.p0(ptr %x)"

/-- The helper frame ends its thread with `pthread_exit` while `g` runs: the thread's stack is
freed (POSIX), a free of the object `g`'s `nofreeobj` parameter holds: UB. -/
def exitObj : String :=
  (framePopObj.replace "declare i32 @pthread_join(i64, ptr)"
      "declare i32 @pthread_join(i64, ptr)\ndeclare void @pthread_exit(ptr)").replace
    "go:\n  ret void\n}\ndefine ptr @worker"
    "go:\n  call void @pthread_exit(ptr null)\n  unreachable\n}\ndefine ptr @worker"

/-- `f(ptr nofree %p)` hands `%p` to a thread it joins before returning, whose start routine
frees it (the attributes `ATTR` on its parameter, varied below): the free, based on the argument, happens before the return
through the join (UB). -/
def spawnArg : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define ptr @worker(ptr ATTR %a) {
  call void @free(ptr %a)
  ret ptr null
}
define void @f(ptr nofree %p) {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %p)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}"

-- A free based on another thread's `nofree` argument, through a callee whose parameter gets a root
-- or directly, that happens before the call's return: UB at the return, on `main`.
#guard verdicts {} nofreeViaCall == ["ub in 0"]
#guard verdicts {} nofreeDirect == ["ub in 0"]
-- A store based on another thread's exact `noalias` argument, through a callee whose parameter gets
-- a root or directly: defined.
#guard verdicts exact noaliasViaCall == ["exit 2"]
#guard verdicts exact noaliasDirect == ["exit 2"]
-- An alloca another thread's `nofreeobj` call holds, ended by `llvm.stackrestore`,
-- `llvm.lifetime.end` or a frame's return while the call runs: not a free, defined.
#guard verdicts {} stackrestoreObj == ["exit 0"]
#guard verdicts {} lifetimeEndObj == ["exit 0"]
#guard verdicts {} framePopObj == ["exit 0"]
-- … freed by `pthread_exit` while the call runs: UB.
#guard (lifetimeEndObj.splitOn "lifetime.end").length == 3
#guard (exitObj.splitOn "pthread_exit").length == 3
#guard verdicts {} exitObj == ["ub in 1"]
#guard scheds.all fun s => runCfgWhy {} exitObj s ==
  "nofreeobj: a stack object freed while another thread's call holds it"
-- A start routine's parameter with a root or without: UB at `f`'s return.
#guard ["", "captures(none) ", "noundef "].all fun a =>
  verdicts {} (spawnArg.replace "ATTR " a) == ["ub in 0"]


/-! ## Blocks another thread may have made (`HeapReg.othersBlock`)

The registry's heap counts every thread's blocks in one global order and tells the running
thread's own stack blocks by its frames (`HeapView.ownStack`). Whether a block another thread made
"existed before the call" in happens-before (a function's `nofree`, `LangRef c46feed:2436-2437`),
and whether `memory(...)`'s exemption of allocas, which are "not externally observable"
(`:2341-2344`), covers another thread's `alloca`, it cannot tell: the step's verdict is
`unsupported`, not UB (`StG.freeAgeUnknown`, `StG.exemptUnknown`). -/

/-- A `nofree` function frees a block the worker made (and `main` joined before the call). -/
def nofreeOthers : String := "
@slot = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define ptr @worker(ptr %a) {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @slot, align 8
  ret ptr null
}
define void @f() nofree {
  %p = load ptr, ptr @slot, align 8
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  call void @f()
  ret i32 0
}"

/-- A `memory(none)` function reads the worker's `alloca`, which the worker keeps live. -/
def exemptOthers : String := "
@slot = global ptr null
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %a) {
entry:
  %x = alloca i32
  store i32 5, ptr %x
  store atomic ptr %x, ptr @slot release, align 8
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret ptr null
}
define i32 @f(ptr %p) memory(none) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %q = load atomic ptr, ptr @slot acquire, align 8
  %z = icmp eq ptr %q, null
  br i1 %z, label %spin, label %go
go:
  %v = call i32 @f(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %v
}"

/-- A function with an exact `noalias` parameter reads through it, then frees its object through
another pointer, `ptr %q` (LangRef `c46feed:1608-1615`). -/
def naFreeSeq : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr noalias %p, ptr %q) {
  %v = load i32, ptr %p
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  call void @f(ptr %m, ptr %m)
  ret i32 0
}"

/-- `naFreeSeq` without the read through the parameter. -/
def naFreeSeqNoAccess : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr noalias %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  call void @f(ptr %m, ptr %m)
  ret i32 0
}"

/-- `naFreeSeq` freeing through the parameter. -/
def naFreeSeqBased : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr noalias %p, ptr %q) {
  %v = load i32, ptr %p
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  call void @f(ptr %m, ptr %m)
  ret i32 0
}"

/-- `describe`'s rendering of an `unsupported` outcome of thread `i`. -/
def unsupportedIn (why : String) (i : Nat) : String :=
  s!"LLVM2Lean.IR.Outcome.unsupported\n  {why.quote} in {i}"

/-- The `nofree` check's verdict on a block another thread may have made. -/
def nofreeOthersWhy : String :=
  "nofree: a function frees a block another thread may have made, whose age against the call the \
    heap cannot judge"

/-- The access check's verdict on another thread's stack block that only the exemption could allow. -/
def exemptOthersWhy : String :=
  "memory(...): an access to another thread's stack block, which LangRef's exemption of allocas \
    may or may not cover"

-- Over the registry: `unsupported`, not UB. The free is valid and only the function's `nofree`
-- forbids it, which LLVM's reading makes UB (docs: threads and GPU launches, "nofree when a block's
-- age is undecided"), but the heap cannot tell whether the worker's block existed before the call
-- (`StG.freeAgeUnknown`): noted for the end of the step (`fnNofreeAgeWhy`, the same text as
-- `nofreeOthersWhy`); the read is the exempt-unknown one (`StG.exemptUnknown`).
#guard verdicts {} nofreeOthers == [unsupportedIn nofreeOthersWhy 0]
#guard verdicts {} exemptOthers == [unsupportedIn exemptOthersWhy 0]
-- Without the registry, the whole memory places every block by its global count (`othersBlock` is
-- `none` at `Mem`) (the gaps without the registry; docs: threads and GPU launches, "What
-- cross-thread checks miss"). Both are UB, LLVM's readings (docs: readings of LangRef, "Frees only
-- a function's nofree forbids"): the free, which only the function's `nofree` forbids
-- (`StG.fnNofreeOnly`), and the read, which only a right `none` forbids (`StG.noneRead`), after the
-- access.
#guard verdictsMem {} nofreeOthers == ["ub in 0"]
#guard verdictsMem {} exemptOthers == ["ub in 0"]

/-- `nofreeOthers` with a free the C library makes UB by itself, an inner pointer (C17 7.22.3.3p2),
in a module that spawns, under a function's `nofree`: UB, not the `unsupported` of the function's
`nofree`, at every heap. `operator delete` of a block `malloc` made (another family: UB by
`operator delete`'s precondition, C++ [new.delete.single]; `Libc.cxxMismatch`) is UB too, before
the free. -/
def nofreeOthersBad (bad : String) : String :=
  (nofreeOthers.replace "declare void @free(ptr)" "declare void @free(ptr)\ndeclare void @_ZdlPv(ptr)").replace
    "  call void @free(ptr %p)" bad
def nofreeOthersInner : String :=
  nofreeOthersBad "  %q = getelementptr i8, ptr %p, i64 1\n  call void @free(ptr %q)"
def nofreeOthersDelete : String := nofreeOthersBad "  call void @_ZdlPv(ptr %p)"
#guard verdicts {} nofreeOthersInner == ["ub in 0"]
#guard verdictsMem {} nofreeOthersInner == ["ub in 0"]
#guard verdicts {} nofreeOthersDelete == ["ub in 0"]
#guard verdictsMem {} nofreeOthersDelete == ["ub in 0"]

/-- `main` allocates a block, the worker frees it, `main` joins, then a `nofree` function frees it
again: a double free (C17 7.22.3.3p2), UB before the function's `nofree`'s `unsupported`, which is
answered only after the free request's own checks (`Libc.freeGuard`'s result) at every heap, the
guessing heap's included, whose record reader does not see the other thread's free. -/
def nofreeDoubleOthers : String := "
@slot = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define ptr @worker(ptr %a) {
  %p = load ptr, ptr @slot, align 8
  call void @free(ptr %p)
  ret ptr null
}
define void @f(ptr %p) nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @slot, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  call void @f(ptr %m)
  ret i32 0
}"
#guard verdicts {} nofreeDoubleOthers == ["ub in 0"]
#guard verdictsMem {} nofreeDoubleOthers == ["ub in 0"]

/-- **The check order at `pthread_exit`** (`tstepR`, `tstepTD`): a start routine with an `alloca`
calls `@f(ptr nofree %p) nofree`; `@f` spawns a thread that frees through `%p`, joins it, then ends
its thread with `pthread_exit`. The other thread's free through a pointer based on the `nofree`
parameter happens before `@f`'s exit: UB, judged by the registry when the exiting thread's
activations settle. `pthread_exit` also frees the start routine's `alloca`, made before `@f`'s
entry, which only `@f`'s function `nofree` forbids: `unsupported`, raised only after the registry
settled, so the exact UB comes first. Without the registry the other thread's free is not judged
against `@f`'s parameter (the gaps without the registry; docs: threads and GPU launches, "What
cross-thread checks miss"): the exit is `unsupported`. -/
def nofreeExitParam : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @pthread_exit(ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define ptr @freer(ptr %p) {
  call void @free(ptr %p)
  ret ptr null
}
define void @f(ptr nofree %p) nofree {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @freer, ptr %p)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  call void @pthread_exit(ptr null)
  unreachable
}
define ptr @start(ptr %a) {
  %x = alloca i32
  store i32 1, ptr %x
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @start, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"
/-- The verdict on a `pthread_exit` whose stack's end breaks only a function's `nofree`. -/
def nofreeExitWhy : String :=
  "nofree: pthread_exit frees a stack object made before a live nofree call of the thread (LangRef \
    gives no consequence to breaking a function's nofree)"
#guard verdicts {} nofreeExitParam == ["ub in 1"]
-- Without the parameter's `nofree`, the registry's own verdict at `@f`'s exit on the other thread's
-- free (`RegEntry.exitWhy`: only the function's `nofree` forbids it) is the step's.
#guard verdicts {} (nofreeExitParam.replace "define void @f(ptr nofree %p) nofree"
  "define void @f(ptr %p) nofree") == [unsupportedIn "nofree: another thread's free of memory \
    older than a nofree call happens before its exit and not before its entry (LangRef gives no \
    consequence to breaking a function's nofree)" 1]
#guard verdictsMem {} nofreeExitParam == [unsupportedIn nofreeExitWhy 1]

/-- `nofreeExitParam` with `@f` invoked from the start routine (a cleanup landing pad, which
glibc's forced unwinding would run) and no function `nofree`: the exit's `unsupported` for the frame
in an `invoke` (`threadExitWhy`) also comes after the registry's UB for the parameter's `nofree`. -/
def nofreeExitInvoke : String :=
  ((nofreeExitParam.replace "define void @f(ptr nofree %p) nofree" "define void @f(ptr nofree %p)").replace
    "define ptr @start(ptr %a) {" "declare i32 @__gxx_personality_v0(...)
define ptr @start(ptr %a) personality ptr @__gxx_personality_v0 {
entry:").replace "  call void @f(ptr %m)
  ret ptr null" "  invoke void @f(ptr %m) to label %ok unwind label %lp
ok:
  ret ptr null
lp:
  %lx = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %lx"
#guard verdicts {} nofreeExitInvoke == ["ub in 1"]
#guard verdicts {} (nofreeExitInvoke.replace "define void @f(ptr nofree %p)" "define void @f(ptr %p)")
  == [unsupportedIn "@pthread_exit with a frame suspended in an invoke: its landing pad would run \
    in glibc's forced unwinding" 1]
-- A free not based on an exact `noalias` parameter after an access through it: UB at the free
-- (`Act.forbidsFree`); none without the access, through the parameter, or at the relaxed
-- configuration.
#guard verdicts exact naFreeSeq == ["ub in 0"]
#guard verdicts exact naFreeSeqNoAccess == ["ret 0"]
#guard verdicts exact naFreeSeqBased == ["ret 0"]
#guard verdicts SemCfg.relaxed naFreeSeq == ["ret 0"]

/-- `naFreeSeqNoAccess` with the parameter `dereferenceable(4)`: its implied read is an access
through it (`LangRef c46feed:1613-1616`, `ParamShadow.derefRead`). -/
def naFreeSeqDeref : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr noalias dereferenceable(4) %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  call void @f(ptr %m, ptr %m)
  ret i32 0
}"

/-- A `nofree` function frees the object of its `nofreeobj` parameter, a block the worker made. -/
def nofreeObjOthers : String := "
@slot = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define ptr @worker(ptr %a) {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @slot, align 8
  ret ptr null
}
define void @f(ptr nofreeobj %p) nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %p = load ptr, ptr @slot, align 8
  call void @f(ptr %p)
  ret i32 0
}"

/-- A `nofree` function of the worker frees a global. -/
def nofreeGlobal : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @free(ptr)
define void @fg() nofree {
  call void @free(ptr @g)
  ret void
}
define ptr @worker(ptr %a) {
  call void @fg()
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

/-- `exemptOthers` with `memory(write)`: the read would read the worker's `alloca` as poison. -/
def exemptOthersWrite : String := "
@slot = global ptr null
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %a) {
entry:
  %x = alloca i32
  store i32 5, ptr %x
  store atomic ptr %x, ptr @slot release, align 8
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret ptr null
}
define i32 @f(ptr %p) memory(write) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %q = load atomic ptr, ptr @slot acquire, align 8
  %z = icmp eq ptr %q, null
  br i1 %z, label %spin, label %go
go:
  %v = call i32 @f(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %v
}"

/-- `exemptOthers` reading past the worker's `alloca`. -/
def exemptOthersOob : String := "
@slot = global ptr null
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %a) {
entry:
  %x = alloca i32
  store i32 5, ptr %x
  store atomic ptr %x, ptr @slot release, align 8
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret ptr null
}
define i32 @f(ptr %p) memory(none) {
  %p4 = getelementptr i8, ptr %p, i64 4
  %v = load i32, ptr %p4
  ret i32 %v
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %q = load atomic ptr, ptr @slot acquire, align 8
  %z = icmp eq ptr %q, null
  br i1 %z, label %spin, label %go
go:
  %v = call i32 @f(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 %v
}"

/-- **A round trip through another thread's rooted call**: `main`'s
`f(ptr nofree %p)` publishes `%p`; the worker passes it to `h(ptr nofree %x)`, which stores it
back; `f` frees it: a free based on `%p` during the call, UB (`LangRef c46feed:1578-1590`). -/
def roundTrip : String := "
@slot = global ptr null
@back = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofree %p) {
entry:
  store ptr %p, ptr @slot, align 8
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  %q = load ptr, ptr @back, align 8
  call void @free(ptr %q)
  ret void
}
define void @h(ptr nofree %x) {
  store ptr %x, ptr @back, align 8
  ret void
}
define ptr @worker(ptr %arg) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  %q = load ptr, ptr @slot, align 8
  call void @h(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

/-- The rule a free breaks, as `runCfgWhy` gives it, on every sampled schedule. -/
def freeWhys (cfg : SemCfg) (src : String) : List String :=
  let rs := scheds.map (runCfgWhy cfg src)
  (rs.foldl (fun acc r => if acc.contains r then acc else r :: acc) []).mergeSort (· ≤ ·)

-- The implied read of `dereferenceable` makes the free UB under exact `noalias`.
#guard freeWhys exact naFreeSeqDeref ==
  ["noalias: a free, not through the parameter, of an object the call accessed through it"]
#guard freeWhys exact naFreeSeq ==
  ["noalias: a free, not through the parameter, of an object the call accessed through it"]
#guard verdicts SemCfg.relaxed naFreeSeqDeref == ["ret 0"]
-- An exact rule decides first: the `nofreeobj` parameter's object (k678-shadow-1); a global (not a
-- heap block whose age is in doubt, k678-shadow-3), whose free C17 makes UB by itself: the free's
-- own check names it (`Mem.free`), not the function's `nofree`.
#guard freeWhys {} nofreeObjOthers == ["nofreeobj: a free of a nofreeobj parameter's object during the call"]
#guard freeWhys {} nofreeGlobal == ["free of memory not allocated by this allocator family"]
-- The exemption: a `memory(write)` read is `unsupported` too; an access past the block keeps its UB.
#guard verdicts {} exemptOthersWrite == [unsupportedIn exemptOthersWhy 0]
#guard verdicts {} exemptOthersOob == ["ub in 0"]
-- The round trip: UB at `main`'s free.
#guard freeWhys {} roundTrip ==
  ["nofree: a free through a pointer based on a nofree parameter during the call"]

/-- **Another thread's free under a `noalias` call**: `main`'s `f(ptr noalias %p)` reads through
`%p`, then the worker frees the object through a pointer not based on it while `f` runs
(`LangRef c46feed:1608-1616`). -/
def naFreeOther : String := "
@slot = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr noalias %p) {
entry:
  %v = load i32, ptr %p, align 4
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define ptr @worker(ptr %a) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  %q = load ptr, ptr @slot, align 8
  call void @free(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m, align 4
  store ptr %m, ptr @slot, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

-- Under exact `noalias` the registry judges it at the free (`Act.noaliasHolds`, `Reg.foreignFree`).
#guard freeWhys exact naFreeOther ==
  ["noalias: a free, not through the parameter, of an object another thread's call accessed through it"]
#guard verdicts SemCfg.relaxed naFreeOther == ["exit 0"]

/-! ## The exemption's refusal after the access's own checks

An access only `memory(...)`'s exemption of allocas could allow, to another thread's stack block
(`StG.exemptUnknown`), is judged under the reading that exempts the block, and the step is
`unsupported` at its end (`StG.deferWhy`, `raiseDeferred`): the access's own UB comes first. -/

/-- `exemptOthers` reading 4 bytes at offset 2 of the worker's 8-byte `alloca`, at `align 4`. -/
def exemptOthersMisaligned : String :=
  (exemptOthers.replace "  %x = alloca i32\n" "  %x = alloca [2 x i32], align 4\n").replace
    "  %v = load i32, ptr %p\n  ret i32 %v\n}\ndefine i32 @main"
    "  %p2 = getelementptr i8, ptr %p, i64 2\n  %v = load i32, ptr %p2, align 4\n  ret i32 %v\n}\ndefine i32 @main"

/-- `exemptOthers` after the worker returned and `main` joined it: its `alloca` is dead. -/
def exemptOthersFreed : String := "
@slot = global ptr null
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %a) {
  %x = alloca i32
  store i32 5, ptr %x
  store ptr %x, ptr @slot, align 8
  ret ptr null
}
define i32 @f(ptr %p) memory(none) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %q = load ptr, ptr @slot, align 8
  %v = call i32 @f(ptr %q)
  ret i32 %v
}"

-- Over the registry the misaligned read is UB, the exemption's refusal coming after the access's
-- own check (it was `unsupported`, the refusal first); without the registry it is UB too. The
-- worker's popped `alloca` is dead, not freed (a stack end is not a free): its read passes the
-- access's own check (poison), so at every heap it is `memory(none)`'s UB (LLVM's reading).
#guard verdicts {} exemptOthersMisaligned == ["ub in 0"]
#guard verdictsMem {} exemptOthersMisaligned == ["ub in 0"]
#guard verdicts {} exemptOthersFreed == ["ub in 0"]
#guard verdictsMem {} exemptOthersFreed == ["ub in 0"]

/-! ## An ended call's roots kept through a rooted call (`Reg.unseenGone`)

Over the registry, a call that ended on another thread, whose exit the running thread has not
seen (`Reg.gone`), still binds that thread's accesses unordered with the exit by its exact
`noalias` parameter (`Reg.goneAccess`). Its root stays on a pointer the running thread passes to a
rooted call (`Ptr.pruneRoots`), so an access through the callee's parameter stays based on it. -/

/-- `noaliasViaCall` with `f` returning without waiting for the worker: the worker's callee `h`
stores through `%q`, based on `f`'s `noalias` argument, unordered with `f`'s exit. -/
def noaliasGoneViaCall : String :=
  noaliasViaCall.replace
    "  store atomic i32 1, ptr @start release, align 4\n  br label %spin\nspin:\n  %d = load atomic i32, ptr @done acquire, align 4\n  %z = icmp eq i32 %d, 0\n  br i1 %z, label %spin, label %out\nout:\n  ret void"
    "  store atomic i32 1, ptr @start release, align 4\n  ret void"

/-- The control: the worker stores to `@g` through a pointer not based on `%p`. -/
def noaliasGoneDirect : String :=
  noaliasGoneViaCall.replace "  call void @h(ptr %q)\n" "  store i32 2, ptr @g, align 4\n"

/-- `noaliasGoneViaCall` with `f`'s parameter `captures(none)` and no `noalias`, the worker storing
through `%q` itself: an access through the root of an ended call, unordered with its return. -/
def capturesGone : String :=
  (noaliasGoneViaCall.replace "define void @f(ptr noalias %p)" "define void @f(ptr captures(none) %p)").replace
    "  call void @h(ptr %q)\n" "  store i32 2, ptr %q, align 4\n"

-- Under exact `noalias` the worker's store through `h`'s parameter stays based on `f`'s argument,
-- `f` ended and its exit unseen: defined (the root is not dropped at `h`'s call). At
-- `SemCfg.relaxed` `noalias` is not judged.
#guard verdicts exact noaliasGoneViaCall == ["exit 2"]
#guard verdicts SemCfg.relaxed noaliasGoneViaCall == ["exit 2"]
-- The control: a store not based on `%p`, unordered with `f`'s exit, is UB.
#guard freeWhys exact noaliasGoneDirect ==
  ["noalias: a byte modified and accessed both through the parameter and not, one of them by \
    another thread during the call"]

/-- `capturesGone` with `f` waiting for the worker's `@done` before it returns: the worker's store
happens before the return. -/
def capturesDuring : String :=
  noaliasDirect.replace "define void @f(ptr noalias %p)" "define void @f(ptr captures(none) %p)"

/-- `capturesGone` with `main` releasing `@start` after `f` returned: the worker's store happens
after the return. -/
def capturesAfterReturn : String :=
  (capturesGone.replace "  store ptr %p, ptr @slot, align 8\n  store atomic i32 1, ptr @start release, align 4\n"
    "  store ptr %p, ptr @slot, align 8\n").replace
    "  call void @f(ptr @g)\n" "  call void @f(ptr @g)\n  store atomic i32 1, ptr @start release, align 4\n"

/-- `capturesGone` under `captures(read_provenance)`: the root withdraws the store only. -/
def capturesGoneRead : String :=
  capturesGone.replace "captures(none)" "captures(read_provenance)"

/-- `capturesGoneRead` with the worker loading through `%q` instead of storing: allowed after the
return. -/
def capturesGoneLoad : String :=
  (capturesGoneRead.replace "  store i32 2, ptr %q, align 4\n" "  %w = load i32, ptr %q, align 4\n")

-- An access through an ended call's `captures(none)` root, unordered with its return, is
-- `unsupported` at the end of its step (`Reg.capturesGone`): LangRef's "performed after the
-- function returns" has no happens-before wording. The registry keeps every ended rooted call while
-- that reading holds (`Act.keptGone`), counted live by the access check. It was UB.
#guard (freeWhys {} capturesGone).all fun r =>
  r.startsWith "LLVM2Lean.IR.Outcome.unsupported" && (r.splitOn Reg.capturesGoneWhy).length == 2
-- The controls: the store happens before the return, defined; after it, UB.
#guard verdicts {} capturesDuring == ["exit 2"]
#guard freeWhys {} capturesAfterReturn == ["captures: an access through the argument after the call ended"]
-- Under `captures(read_provenance)` the unordered store is `unsupported` too, and a load is allowed.
#guard freeWhys {} capturesGoneRead == freeWhys {} capturesGone
#guard verdicts {} capturesGoneLoad == ["exit 1"]

/-! ## The exit writes

At a normal return `initializes` writes undef to the unmarked bytes of its range
(`LangRef c46feed:1885-1886`), a write of the callee through its argument. It is judged as a store
through the argument (`checkFinalize`, `IR/Sem/Frame.lean`): by the other threads' live and ended
activations, and by the running thread's activations below the returning one. Each program below
has `@h(ptr @g)` in place of a store through `@g`, `@h` returning without storing, and gets the
verdicts of that store. A `dead_on_return` callee that stores nothing writes nothing (LangRef: "any
memory written through the pointer during the execution of the function"): defined. -/

/-- `define void @h(ptr<attr> %q)<fnAttr>` with the body `body`, then `ret void`. -/
def hDef (attr : String) (body : String := "") (fnAttr : String := "") : String :=
  s!"\ndefine void @h(ptr{attr} %q){fnAttr} \{\n{body}  ret void\n}\n"

/-- T1 with `main` returning 0 and the worker's store through `@g` replaced by `@h(ptr @g)`, its
parameter `initializes((0, 4))`: the poison is written during `f`'s `noalias` call. -/
def initDuring (attr : String := " initializes((0, 4))") : String :=
  (((include_str "t1_noalias_during.ll").replace "  %v = load i32, ptr @g\n  ret i32 %v"
    "  ret i32 0").replace "  store i32 2, ptr @g, align 4\n" "  call void @h(ptr @g)\n") ++
    hDef attr

-- During `f`'s `noalias` call, as T1's store is: UB. No attribute, or `dead_on_return` with
-- nothing stored, writes nothing.
#guard verdicts exact (initDuring) == ["ub in 1"]
#guard verdicts exact (initDuring "") == ["exit 0"]
#guard verdicts exact (initDuring " dead_on_return") == ["exit 0"]

/-- The worker's `@h(ptr @g)` unordered with `main`'s `@f(ptr noalias @g)`, which stores through
`%p`. -/
def initUnord (attr : String) : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
  call void @h(ptr @g)
  ret ptr null
}
define void @f(ptr noalias %p) {
  store i32 1, ptr %p, align 4
  ret void
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr @g)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}" ++ hDef attr

-- UB on every schedule, as a store in place of the call is: during `f` (its live activation),
-- before its entry (`RegEntry.enter`) or after its exit (`Reg.goneAccess`); a range of two bytes
-- too.
#guard verdicts exact (initUnord " initializes((0, 4))") == ["ub in 0", "ub in 1"]
#guard verdicts exact (initUnord " initializes((0, 2))") == ["ub in 0", "ub in 1"]
#guard verdicts exact (initUnord "") == ["exit 0"]

/-- On the calling thread: `@f(ptr noalias %p)` stores through `%p`, then calls `@h` on `arg`
(`@g`, not based on `%p`, or `%p`). -/
def initCaller (attr : String) (arg : String := "@g") (body : String := "")
    (fnAttr : String := "") : String := s!"
@g = global i32 0
define void @f(ptr noalias %p) \{
  store i32 1, ptr %p, align 4
  call void @h(ptr {arg})
  ret void
}
define i32 @main() \{
  call void @f(ptr @g)
  ret i32 0
}" ++ hDef attr body fnAttr

-- The poison through `@g`, not based on `%p`, to a byte `f` modified through `%p`
-- (`LangRef c46feed:1511-1514`); not with the `noalias` check off (`SemCfg.relaxed`).
#guard runCfgWhy exact (initCaller " initializes((0, 4))") (fun _ => 0) ==
  "noalias: a byte modified and accessed both through the parameter and not"
#guard runCfg {} (initCaller " initializes((0, 4))") (fun _ => 0) == "ub in 0"
#guard runCfg SemCfg.relaxed (initCaller " initializes((0, 4))") (fun _ => 0) == "ret 0"
-- Through `%p`, based on it, with `@h`'s `captures(none)` root on the argument: defined. A range
-- outside the block, no attribute, or `dead_on_return` with nothing stored: no write.
#guard runCfg exact (initCaller " captures(none) initializes((0, 4))" "%p") (fun _ => 0) == "ret 0"
#guard runCfg exact (initCaller " initializes((4, 8))") (fun _ => 0) == "ret 0"
#guard runCfg exact (initCaller "") (fun _ => 0) == "ret 0"
#guard runCfg exact (initCaller " dead_on_return") (fun _ => 0) == "ret 0"

/-! ### An exit write under the limits it meets

The poison is the attribute's effect at the return, not an access of the function: its other
parameters' shadows do not judge it (`checkFinalize`). Where its `memory(...)`, `readonly` or
`readnone` forbids writing the argument and the write would write bytes, LLVM's passes read the
write two ways, and the return is `unsupported` (`StG.exitAt`; below). -/

/-- `@h` on `@g` alone, from `main`, with its parameter `attr`, its function attributes `fnAttr`. -/
def initSelf (attr fnAttr : String) : String := "
@g = global i32 0
define i32 @main() {
  call void @h(ptr @g)
  ret i32 0
}" ++ hDef attr "" fnAttr

#guard runCfg exact (initSelf " initializes((0, 4))" " memory(none)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initSelf " initializes((0, 4))" " memory(argmem: read)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initSelf " readonly initializes((0, 4))" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initSelf " initializes((0, 4))" " memory(argmem: write)") (fun _ => 0) ==
  "ret 0"

/-- `@h`'s own `noalias` parameter `%a` modifies `@g`, which its `initializes` parameter `%q`
leaves unmarked: the poison through `%q` is not judged by `%a`'s shadow. -/
def initOwnNoalias : String := "
@g = global i32 0
define void @h(ptr noalias %a, ptr initializes((0, 4)) %q) {
  store i32 1, ptr %a, align 4
  ret void
}
define i32 @main() {
  call void @h(ptr @g, ptr @g)
  ret i32 0
}"
#guard runCfg exact initOwnNoalias (fun _ => 0) == "ret 0"

/-! ### A caller's rights, `readonly` and `readnone` do not judge the exit write

LLVM 23.1.6's FunctionAttrs reads the exit poison as no access of the caller: on the module with no
attribute on `@g`, it makes `@g` `readonly` and `memory(argmem: read)`, and `@f` `memory(none)`
(`FunctionAttrs.cpp:934-956`), while its `initializes` inference counts the same call as writing the
range (`:738-757`). Where those attributes forbid writing the argument, the return is `unsupported`
(`StG.exitAt`); where no limit forbids it, the callers' rights do not judge it (`Act.exitView`,
`checkFinalize`). A caller's `noalias` still judges it (`initCaller`). -/

/-- `main` stores 7 in an `alloca` and passes it to `@g(ptr{gAttr} %p){gFn}`, which passes `%p` to
`{callee}`, a function with an `initializes((0, 4))` parameter that writes nothing, then loads
through `%p` when `load` (the bytes are poison) and returns 0. -/
def initCallerRights (gAttr gFn : String) (callee : String := "@f") (fFn : String := "")
    (load : Bool := true) : String := s!"
define void @f(ptr initializes((0, 4)) %p){fFn} \{
  ret void
}
declare void @e(ptr initializes((0, 4))) memory(none) nounwind
define i32 @g(ptr{gAttr} %p){gFn} \{
  call void {callee}(ptr %p)
{if load then "  %v = load i32, ptr %p\n" else ""}  ret i32 0
}
define i32 @main() \{
  %a = alloca i32
  store i32 7, ptr %a
  %r = call i32 @g(ptr %a)
  ret i32 %r
}"

-- The module with no attribute on `@g`: defined (the poison is not used). FunctionAttrs' attributes
-- on it, alone and together (`readonly`, `memory(argmem: read)`), and a `readnone`
-- caller of a `memory(none)` callee: a limit forbids the write, `unsupported` (`StG.exitAt`).
#guard runCfg exact (initCallerRights "" "") (fun _ => 0) == "ret 0"
#guard runCfg exact (initCallerRights " readonly" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initCallerRights "" " memory(argmem: read)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initCallerRights " readonly captures(none)" " memory(argmem: read)" "@f"
  " memory(none)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initCallerRights " readnone" " memory(none)" "@f" " memory(none)" false)
  (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
-- An external callee's exit write (its environment frame, `envRelease`) under the same caller.
#guard runCfg exact (initCallerRights " readonly" " memory(argmem: read)" "@e") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0

/-! ### An exit write a limit forbids: `unsupported`

Where the callee's or a caller's `memory(...)`, `readonly` or `readnone` forbids writing the
argument, LLVM 23.1.6's passes read the exit write two ways (`StG.exitAt`): DSE deletes a store
before such a call, InstCombine and Sink move a load of the range across it (`c97`); FunctionAttrs'
`initializes` inference counts the call as writing the range, its memory inference makes the callee
`memory(none)` (`c100`). The return is `unsupported`. Elsewhere the bytes are poison, and `main`
branches on poison (UB). -/

/-- `main` stores 7 in an `alloca` and passes it to `@g(ptr{gAttr} %p){gFn}`, which calls
`{callee}` (`@f(ptr{fAttr} initializes((0, 4)) %p){fFn}`, which writes nothing, or the external
`@e`, `memory(none)`) on it and returns what it loads through `%p`; `main` returns 1 when it is 7,
and branches on poison where the exit write happened. -/
def initKeep (fAttr fFn gAttr gFn : String) (callee : String := "@f") : String := s!"
define void @f(ptr{fAttr} initializes((0, 4)) %p){fFn} \{
  ret void
}
declare void @e(ptr initializes((0, 4))) memory(none) nounwind
define i32 @g(ptr{gAttr} %p){gFn} \{
  call void {callee}(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32
  store i32 7, ptr %a
  %v = call i32 @g(ptr %a)
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}"

-- No limit, or a callee that may write its argument: the bytes are poison.
#guard runCfg exact (initKeep "" "" "" "") (fun _ => 0) == "ub in 0"
#guard runCfg exact (initKeep "" " memory(argmem: write)" "" "") (fun _ => 0) == "ub in 0"
-- The callee's own limit (`c97`; `c100`, FunctionAttrs' output), a caller's (`c100`'s `@g`), an
-- external `memory(none)` callee: `unsupported`.
#guard runCfg exact (initKeep "" " memory(none)" "" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep "" " memory(argmem: read)" "" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep " readonly" "" "" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep " readnone" " memory(none)" " readonly" " memory(argmem: read)")
  (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep "" "" "" " memory(argmem: read)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep "" "" " readonly" "") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0
#guard runCfg exact (initKeep "" "" "" "" "@e") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0

/-- `@g`, `memory(none)`, passes its own `alloca` to `@f(ptr initializes((0, 4)))`: its own allocas
are exempt from its limit (`Act.exempt`), so the write happens and `@g` branches on poison. -/
def initKeepOwn : String := "
define void @f(ptr initializes((0, 4)) %p) {
  ret void
}
define i32 @g() memory(none) {
  %a = alloca i32
  store i32 7, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @g()
  ret i32 %r
}"
#guard runCfg exact initKeepOwn (fun _ => 0) == "ub in 0"

-- A caller's `noalias` still judges the write where it happens (`initCaller`, UB); where the
-- callee's `memory(none)` forbids it: `unsupported`.
#guard runCfg exact (initCaller " initializes((0, 4))" "@g" "" " memory(none)") (fun _ => 0) ==
  unsupportedIn exitAtWhy 0

/-- **Known gap: the `dead_on_*` poison across threads.** The worker's `@h(ptr dead_on_return
%q)` stores through `%q`, publishes it (`@a`), waits for `main`'s `@f(ptr noalias @g)` to store
through `%p` (`@b`), and returns during `f`: LangRef overwrites the byte `%q` wrote with poison
then, a write during `f` to a byte `f` modified through `%p`, UB (`LangRef c46feed:1523-1527`). The
live activation does not judge the `dead_on_*` poison (`CReq.hbOps`'s doc; `initializes`' poison is
judged, `checkFinalize`), so the run exits; a fix makes it `["ub in 1"]`. -/
def deadGap : String := "
@g = global i32 0
@a = global i32 0
@b = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @h(ptr dead_on_return %q) {
entry:
  store i32 2, ptr %q, align 4
  store atomic i32 1, ptr @a release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @b acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}
define ptr @worker(ptr %arg) {
  call void @h(ptr @g)
  ret ptr null
}
define void @f(ptr noalias %p) {
entry:
  store i32 1, ptr %p, align 4
  store atomic i32 1, ptr @b release, align 4
  ret void
}
define i32 @main() {
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %d = load atomic i32, ptr @a acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %go
go:
  call void @f(ptr @g)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"
-- known gap: the `dead_on_*` poison is judged only by the activations another thread enters later.
#guard verdicts exact deadGap == ["exit 0"]

end LLVM2Lean.Tests.IR.Concurrency.Xthread
