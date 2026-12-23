import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# Happens-before bounds of an activation across threads (`Reg.hb`, `IR/Concurrency/Registry.lean`)

LangRef bounds a call by happens-before: `noalias` and `nofreeobj` bind another thread's access or
free unless it happens before the call's entry or the exit happens before it
(`LangRef c46feed:1523-1527`, `:1594-1606`); a parameter `nofree` forbids a free through a pointer
based on it that happens before the return (`:1579-1590`); the function's `nofree` a free of older
memory that happens before the exit and not before the entry (`:2435-2441`). Each program below
orders the other thread's access or free by a flag, scheduled on the same side of the call in every
schedule, once with `monotonic` accesses (no happens-before) and once with release and acquire
(happens-before). The registry's clocks give LangRef's verdict on every sampled schedule; without
the clocks (the call's interval in the run's order) the `monotonic` and the synchronised version
got the same verdict.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.Hb

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread

/-- Parse, elaborate, check and run `main` of `src` in the pool over the registry under
configuration `cfg` and schedule `sched`, every thread at the zero oracle; UB's message in place of
`ub in i`. -/
def runWhy (cfg : SemCfg) (src : String) (sched : Nat → Nat) : String :=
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

/-- The exact `noalias` check (the default, off at `SemCfg.relaxed`; docs: attributes and operand
bundles, "noalias"). -/
def exact : SemCfg := { noaliasExact := true }

/-- A pseudo-random schedule from a seed (a multiplicative hash of the pool step). -/
def mixSched (seed : Nat) (n : Nat) : Nat := ((n + 1) * 2654435761 + seed * 40503) / 65536 % 13

/-- The sampled schedules: `main` first, or the worker first, for `k` pool steps, then round
robin; and twelve hashed ones. -/
def scheds : List (Nat → Nat) :=
  (List.range 30).map (fun k n => if n < k then 0 else n) ++
  (List.range 30).map (fun k n => if n < k then 1 else n) ++ (List.range 12).map mixSched

/-- The verdicts of `src` under `cfg` on every sampled schedule, without repetition. -/
def verdicts (cfg : SemCfg) (src : String) : List String :=
  (scheds.map (runWhy cfg src)).eraseDups

/-! ## `noalias`: another thread's write before the entry -/

/-- The worker writes `@g`, then sets `@flag` with ordering `ord`; `main` waits for the flag, then
calls `f(ptr noalias @g)`, which reads `@g` through its parameter. The write is scheduled before
the entry in every schedule. -/
def beforeEntry (st ld : String) : String := s!"
@g = global i32 0
@flag = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @f(ptr noalias %p) \{
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define ptr @worker(ptr %arg) \{
  store i32 7, ptr @g, align 4
  store atomic i32 1, ptr @flag {st}, align 4
  ret ptr null
}
define i32 @main() \{
entry:
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %wait
wait:
  %i = load atomic i32, ptr @flag {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %v = call i32 @f(ptr @g)
  ret i32 %v
}"

-- Through `monotonic` accesses the write does not happen before the entry: it is during the call
-- for `noalias`, a byte modified outside the parameter and read through it, UB.
#guard verdicts exact (beforeEntry "monotonic" "monotonic") ==
  ["noalias: a byte modified and accessed both through the parameter and not"]

-- Released and acquired, the write happens before the entry: defined.
#guard verdicts exact (beforeEntry "release" "acquire") == ["exit 7"]

-- Without the exact `noalias` check (`SemCfg.relaxed`), no `noalias` verdict.
#guard verdicts SemCfg.relaxed (beforeEntry "monotonic" "monotonic") == ["exit 7"]

/-! ## `noalias`: another thread's read after the exit -/

/-- `main` calls `f(ptr noalias @g)`, which writes `@g` through its parameter, then sets `@flag`
with ordering `st`; the worker waits for the flag, then reads `@g`. The read is scheduled after the
exit in every schedule. -/
def afterExit (st ld : String) : String := s!"
@g = global i32 0
@flag = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define void @f(ptr noalias %p) \{
  store i32 5, ptr %p, align 4
  ret void
}
define ptr @worker(ptr %arg) \{
entry:
  br label %wait
wait:
  %i = load atomic i32, ptr @flag {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %v = load i32, ptr @g, align 4
  ret ptr null
}
define i32 @main() \{
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr @g)
  store atomic i32 1, ptr @flag {st}, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

-- Through `monotonic` accesses the exit does not happen before the read: UB (a byte written through
-- the parameter and read outside it, by another thread).
#guard verdicts exact (afterExit "monotonic" "monotonic") ==
  ["noalias: a byte modified and accessed both through the parameter and not, one of them by \
    another thread during the call"]

-- Released and acquired, the exit happens before the read: defined.
#guard verdicts exact (afterExit "release" "acquire") == ["exit 0"]

/-! ## `nofreeobj`: another thread's free after the exit -/

/-- `main` calls `f(ptr nofreeobj %m)` on a heap object, then sets `@flag` with ordering `st`; the
worker waits for the flag, then frees the object. -/
def freeAfterExit (st ld : String) : String := s!"
@obj = global ptr null
@flag = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofreeobj %p) \{
  ret void
}
define ptr @worker(ptr %arg) \{
entry:
  br label %wait
wait:
  %i = load atomic i32, ptr @flag {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %p = load ptr, ptr @obj, align 8
  call void @free(ptr %p)
  ret ptr null
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  store atomic i32 1, ptr @flag {st}, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

-- Through `monotonic` accesses the exit does not happen before the free: UB.
#guard verdicts {} (freeAfterExit "monotonic" "monotonic") ==
  ["nofreeobj: an object freed while another thread's call holds it"]

-- Released and acquired: defined.
#guard verdicts {} (freeAfterExit "release" "acquire") == ["exit 0"]

/-! ## `nofreeobj`: another thread's free before the entry -/

/-- The worker frees the object `main` allocated, then sets `@flag` with ordering `st`; `main` waits
for the flag, then calls `f(ptr nofreeobj %m)` on the freed object. -/
def freeBeforeEntry (st ld : String) : String := s!"
@flag = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofreeobj %p) \{
  ret void
}
define ptr @worker(ptr %arg) \{
  call void @free(ptr %arg)
  store atomic i32 1, ptr @flag {st}, align 4
  ret ptr null
}
define i32 @main() \{
entry:
  %m = call ptr @malloc(i64 4)
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %m)
  br label %wait
wait:
  %i = load atomic i32, ptr @flag {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  call void @f(ptr %m)
  ret i32 0
}"

-- Through `monotonic` accesses the free does not happen before the entry: UB.
#guard verdicts {} (freeBeforeEntry "monotonic" "monotonic") ==
  ["nofreeobj: an object freed by another thread, the free not happening before the call"]

-- Released and acquired, the free happens before the entry: defined.
#guard verdicts {} (freeBeforeEntry "release" "acquire") == ["exit 0"]

/-! ## A parameter `nofree`: a free inside the call, judged at the return -/

/-- `f(ptr nofree %p)` publishes `%p` in `@shared` and sets `@go` (release); the worker waits for
it, frees the object through the published pointer (based on `%p`), then sets `@done` with ordering
`st`; `f` waits for `@done` with ordering `ld` and returns. The free is scheduled inside the call
in every schedule. -/
def freeInside (st ld : String) : String := s!"
@shared = global ptr null
@go = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofree %p) \{
entry:
  store ptr %p, ptr @shared, align 8
  store atomic i32 1, ptr @go release, align 4
  br label %wait
wait:
  %i = load atomic i32, ptr @done {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %out
out:
  ret void
}
define ptr @worker(ptr %arg) \{
entry:
  br label %wait
wait:
  %i = load atomic i32, ptr @go acquire, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %p = load ptr, ptr @shared, align 8
  call void @free(ptr %p)
  store atomic i32 1, ptr @done {st}, align 4
  ret ptr null
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  ret i32 0
}"

-- Through `monotonic` accesses the free does not happen before the return: defined (UB with the
-- call's interval in the run's order, stricter than LangRef).
#guard verdicts {} (freeInside "monotonic" "monotonic") == ["exit 0"]

-- Released and acquired, the free happens before the return: UB at the return.
#guard verdicts {} (freeInside "release" "acquire") ==
  ["nofree: another thread's free through a pointer based on a nofree parameter happens before \
    the call's return"]

/-! ## The function's `nofree`: a free another thread makes for the call (item 2) -/

/-- `main` allocates an object, then calls the `nofree` function `f`, which sets `@go` (release),
waits for `@done` with ordering `ld` and returns; the worker waits for `@go`, frees the object
(older than the call), then sets `@done` with ordering `st`. -/
def arrangedFree (st ld : String) : String := s!"
@obj = global ptr null
@go = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f() nofree \{
entry:
  store atomic i32 1, ptr @go release, align 4
  br label %wait
wait:
  %i = load atomic i32, ptr @done {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %out
out:
  ret void
}
define ptr @worker(ptr %arg) \{
entry:
  br label %wait
wait:
  %i = load atomic i32, ptr @go acquire, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %p = load ptr, ptr @obj, align 8
  call void @free(ptr %p)
  store atomic i32 1, ptr @done {st}, align 4
  ret ptr null
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f()
  ret i32 0
}"

-- Released and acquired, the free happens before the exit and not before the entry: the call
-- freed memory older than it through synchronisation, which only the function's `nofree` forbids:
-- `unsupported` at its exit (LangRef gives a function's `nofree` no consequence).
#guard (verdicts {} (arrangedFree "release" "acquire")) != []
#guard (verdicts {} (arrangedFree "release" "acquire")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "LangRef gives no consequence to breaking a function's nofree").length > 1

-- Through `monotonic` accesses the free does not happen before the exit: defined.
#guard verdicts {} (arrangedFree "monotonic" "monotonic") == ["exit 0"]

/-! ## An environment step the clocks do not see -/

/-- `freeInside` with `f` calling an external function `@ext` after the free and before it
returns: the external call may synchronise (not `nosync`), an edge the clocks do not see, which
may order the free before the return (`Reg.envSyncs`): `unsupported`, where `nosync` on the call
keeps it defined. -/
def freeInsideEnv (attrs : String) : String :=
  ((freeInside "monotonic" "monotonic").replace "out:\n  ret void"
    s!"out:\n  call void @ext() {attrs}\n  ret void").replace
    "declare void @free(ptr)" "declare void @free(ptr)\ndeclare void @ext()"

-- An external call that may synchronise follows the free: `unsupported` at the return.
#guard (verdicts {} (freeInsideEnv "")) != []
#guard (verdicts {} (freeInsideEnv "")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "if an environment step that may synchronise orders it so").length > 1

-- A `nosync` external call: the clocks see everything, the free does not happen before the return.
#guard verdicts {} (freeInsideEnv "nosync") == ["exit 0"]

/-- `beforeEntry` with the worker calling an external function `@ext` (`attrs`) after its write:
one that may synchronise may order the write before the entry, an edge the clocks do not see. -/
def beforeEntryEnv (attrs : String) : String :=
  ((beforeEntry "monotonic" "monotonic").replace "  store i32 7, ptr @g, align 4\n"
    s!"  store i32 7, ptr @g, align 4\n  call void @ext() {attrs}\n").replace
    "declare i32 @pthread_create(ptr, ptr, ptr, ptr)"
    "declare i32 @pthread_create(ptr, ptr, ptr, ptr)\ndeclare void @ext()"

-- An external call that may synchronise after the write: `unsupported` at the entry, on every
-- sampled schedule, where the `nosync` call leaves the UB.
#guard (verdicts exact (beforeEntryEnv "")) != []
#guard (verdicts exact (beforeEntryEnv "")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "unless an environment step that may synchronise orders it").length > 1
#guard verdicts exact (beforeEntryEnv "nosync") ==
  ["noalias: a byte modified and accessed both through the parameter and not"]

/-- `freeBeforeEntry` with the worker calling `@ext` (`attrs`) after its free. -/
def freeBeforeEntryEnv (attrs : String) : String :=
  ((freeBeforeEntry "monotonic" "monotonic").replace "  call void @free(ptr %arg)\n"
    s!"  call void @free(ptr %arg)\n  call void @ext() {attrs}\n").replace
    "declare void @free(ptr)" "declare void @free(ptr)\ndeclare void @ext()"

#guard (verdicts {} (freeBeforeEntryEnv "")) != []
#guard (verdicts {} (freeBeforeEntryEnv "")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "unless an environment step that may synchronise orders it").length > 1
#guard verdicts {} (freeBeforeEntryEnv "nosync") ==
  ["nofreeobj: an object freed by another thread, the free not happening before the call"]

/-- `afterExit` with `main` calling `@ext` (`attrs`) after `f` returns. -/
def afterExitEnv (attrs : String) : String :=
  ((afterExit "monotonic" "monotonic").replace "  call void @f(ptr @g)\n"
    s!"  call void @f(ptr @g)\n  call void @ext() {attrs}\n").replace
    "declare i32 @pthread_join(i64, ptr)" "declare i32 @pthread_join(i64, ptr)\ndeclare void @ext()"

-- An external call that may synchronise after the exit: the read it may order after the exit is
-- `unsupported`, raised at the end of the reading step (`Reg.goneAccess`, `Reg.doubts`), on every
-- sampled schedule; under `nosync` the UB stays.
#guard (verdicts exact (afterExitEnv "")) != []
#guard (verdicts exact (afterExitEnv "")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "unless an environment step that may synchronise orders it after").length > 1
#guard verdicts exact (afterExitEnv "nosync") ==
  ["noalias: a byte modified and accessed both through the parameter and not, one of them by \
    another thread during the call"]

/-- `freeAfterExit` with `main` calling `@ext` (`attrs`) after `f` returns. -/
def freeAfterExitEnv (attrs : String) : String :=
  ((freeAfterExit "monotonic" "monotonic").replace "  call void @f(ptr %m)\n"
    s!"  call void @f(ptr %m)\n  call void @ext() {attrs}\n").replace
    "declare void @free(ptr)" "declare void @free(ptr)\ndeclare void @ext()"

-- The same for the free after the exit (`Reg.goneFreeWhy`, noted with the free, `WithReg.noteFrees`).
#guard (verdicts {} (freeAfterExitEnv "")) != []
#guard (verdicts {} (freeAfterExitEnv "")).all fun v =>
  v.startsWith "LLVM2Lean.IR.Outcome.unsupported" &&
    (v.splitOn "unless an environment step that may synchronise orders it after").length > 1
#guard verdicts {} (freeAfterExitEnv "nosync") ==
  ["nofreeobj: an object freed while another thread's call holds it"]

end LLVM2Lean.Tests.IR.Concurrency.Registry.Hb
