import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.ThreadReg
import LLVM2Lean.IR.Concurrency.Bind.LogShape

/-!
# Tests of `errno` in threads other than the initial one (`initStep`, `errnoEnd`, `Fam.lib`)

Whole programs linked by the start link (`Start.link`), run from the start function in the pool
over the whole memory (`runThreads`, the program `tprog`), and once over the registry of live
rooted activations (`runThreadsR`). Each thread other than the initial one gets its own `errno`
object, a block of the C library's family that its first step allocates and its end releases (C17
7.5p2, thread storage duration): two threads' objects are distinct, a child's failing `malloc`
sets its own only, an access after the thread's end is UB (C17 6.2.4p2), and a module without an
object runs as before. The setup control a spawn starts has a step's shape (`CtlLog`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.ErrnoThreads

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency

/-- The pool's oracle: the main thread at the zero oracle, every other thread at the environment
answers `env`, then zero; the schedule `sched`. -/
def porc (sched : Nat → Nat) (env : List Nat) : POrc :=
  { thr := fun t => if t = .root then Orc.zero else Orc.ofList [] env, sched }

/-- How a pool run ended: `exit c`, or a thread's other outcome, or the stop. -/
def describe {μ σ C Mv : Type} (r : Except (Tid × Fault Outcome) Unit) (_ : Cfg σ μ Event C Ret)
    (_ : List (Ev Event Mv)) : String :=
  match r with
  | .ok () => "stop"
  | .error (_, .err (.exit c)) => s!"exit {c.toNat}"
  | .error (i, .err (.ub _)) => s!"ub in {i.enc}"
  | .error (i, .err (.unsupported w)) => s!"unsupported in {i.enc}: {w}"
  | .error (i, .err e) => s!"{repr e} in {i.enc}"
  | .error (i, .join t _) => s!"join fault {i.enc} {t.enc}"
  | .error (i, .bar b _) => s!"barrier fault {i.enc} {b.enc}"

/-- The module of `src`, checked, then linked when `link`. -/
def modOf (src : String) (link : Bool) : Except String (Module × FnId) := do
  let m ← elaborateText src
  m.wf
  if link then
    let lm ← (Start.link m).mapError (s!"refused: {·}")
    return (lm, Start.startFn lm)
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  return (m, f)

/-- Run `src` in the pool over the whole memory (`tprog`), linked unless `link` is false, the
other threads at the environment answers `env`, the main thread first at every step unless
`sched` says otherwise. -/
def runPool (src : String) (cfg : SemCfg := {}) (env : List Nat := []) (link := true)
    (sched : Nat → Nat := fun _ => 0) : String :=
  match modOf src link with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads cfg m f [] (porc sched env) with
    | .ret l (r, k) => describe r k l
    | .div _ => "diverges"

/-- The same over the registry of live rooted activations (`runThreadsR`). -/
def runPoolR (src : String) (cfg : SemCfg := {}) (env : List Nat := []) : String :=
  match modOf src true with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR cfg m f [] (porc (fun _ => 0) env) with
    | .ret l (r, k) => describe r k l
    | .div _ => "diverges"

/-- A configuration under which every allocation of the C library fails: a heap cap of no byte. -/
def noHeap : SemCfg := { heapLimit := some 0 }

/-- The declarations every program below uses. -/
def decls : String := "
declare ptr @__errno_location()
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

/-- `main` starting `@worker` with argument `%a`, joining it, then running `body` (which ends
the function). -/
def mainWith (arg body : String) : String := s!"
define i32 @main() \{
  %t = alloca i64
  %me = call ptr @__errno_location()
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr {arg})
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
{body}
}"

/-! ## Two threads, two objects -/

/-- The child compares its object's address with the main thread's (its argument) and writes `5`
into its own; the main thread reads its own and the comparison. -/
def distinctSrc : String := decls ++ "
@g = global i32 0
define ptr @worker(ptr %arg) {
  %e = call ptr @__errno_location()
  %ne = icmp ne ptr %e, %arg
  store i32 5, ptr %e
  %z = zext i1 %ne to i32
  store i32 %z, ptr @g
  ret ptr null
}" ++ mainWith "%me" "
  %m = load i32, ptr %me
  %c = load i32, ptr @g
  %c10 = mul i32 %c, 10
  %s = add i32 %c10, %m
  ret i32 %s"

-- The objects differ (`1`), and the child's store leaves the main thread's at zero.
#guard runPool distinctSrc == "exit 10"
#guard runPool distinctSrc (sched := fun n => n) == "exit 10"
#guard runPoolR distinctSrc == "exit 10"

/-- The child returns its object's value at its start through `@g`. -/
def initialSrc : String := decls ++ "
@g = global i32 0
define ptr @worker(ptr %arg) {
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  store i32 %v, ptr @g
  ret ptr null
}" ++ mainWith "null" "
  %c = load i32, ptr @g
  ret i32 %c"

-- A child's object starts at an environment answer, a defined `int` (C17 7.5p3 leaves it
-- indeterminate): `0` at the zero oracle, `7` where the child's first answer is `7`.
#guard runPool initialSrc == "exit 0"
#guard runPool initialSrc (env := [7]) == "exit 7"

/-! ## A child's failing `malloc` sets its own `errno` only -/

/-- The child's `malloc` fails under `noHeap`; it returns its `errno` through `@g`, the main
thread returns that plus `1000` times its own. -/
def mallocSrc : String := decls ++ "
declare ptr @malloc(i64)
@g = global i32 0
define ptr @worker(ptr %arg) {
  %p = call ptr @malloc(i64 8)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  store i32 %v, ptr @g
  ret ptr null
}" ++ mainWith "null" "
  %m = load i32, ptr %me
  %c = load i32, ptr @g
  %m1000 = mul i32 %m, 1000
  %s = add i32 %c, %m1000
  ret i32 %s"

-- `ENOMEM` (12) in the child, the main thread's still zero.
#guard runPool mallocSrc noHeap == "exit 12"

/-! ## The object's end: the thread's end -/

/-- The child publishes its object's address; the main thread reads through it after the join. -/
def afterJoinSrc (exit : Bool) : String := decls ++ "
declare void @pthread_exit(ptr)
@q = global ptr null
define ptr @worker(ptr %arg) {
  %e = call ptr @__errno_location()
  store ptr %e, ptr @q
" ++ (if exit then "  call void @pthread_exit(ptr null)\n  unreachable\n" else "  ret ptr null\n") ++
  "}" ++ mainWith "null" "
  %p = load ptr, ptr @q
  %v = load i32, ptr %p
  ret i32 %v"

-- Released at the thread's end, by its return and by `pthread_exit`: the read after the join is
-- UB (C17 6.2.4p2), in the main thread.
#guard runPool (afterJoinSrc false) == "ub in 0"
#guard runPool (afterJoinSrc true) == "ub in 0"

/-- The child frees its own object. -/
def freeSrc : String := decls ++ "
declare void @free(ptr)
define ptr @worker(ptr %arg) {
  %e = call ptr @__errno_location()
  call void @free(ptr %e)
  ret ptr null
}" ++ mainWith "null" "
  ret i32 0"

-- No program deallocator matches the C library's family (`Fam.lib`): UB in the child.
#guard runPool freeSrc == "ub in 1"

/-! ## The `errnomem` rights judge the running thread's object -/

/-- The child stores into its own object (`own`) or into the main thread's (its argument) from a
function whose `memory(...)` is `attrs`. -/
def rightsSrc (attrs : String) (own : Bool) : String := decls ++ s!"
define void @set(ptr %p) memory({attrs}) \{
  store i32 1, ptr %p
  ret void
}
define ptr @worker(ptr %arg) \{
  %e = call ptr @__errno_location()
  call void @set(ptr {if own then "%e" else "%arg"})
  ret ptr null
}" ++ mainWith "%me" "
  %m = load i32, ptr %me
  ret i32 %m"

-- The child's own object counts under `errnomem`, and, through `@set`'s argument, under `argmem`
-- too (`Act.errnoView`): a store under `errnomem: write` alone is defined, as is one under
-- `memory(readwrite, errnomem: none)`, whose `argmem` is `readwrite`; under neither right it is UB.
#guard runPool (rightsSrc "errnomem: write" true) == "exit 0"
#guard runPool (rightsSrc "readwrite, errnomem: none" true) == "exit 0"
#guard runPool (rightsSrc "read, errnomem: none" true) == "ub in 1"
-- The main thread's object is another thread's to the child, judged as `other`: a
-- store under `errnomem: write` alone is UB, one under `memory(readwrite, errnomem: none)` defined.
#guard runPool (rightsSrc "errnomem: write" false) == "ub in 1"
#guard runPool (rightsSrc "readwrite, errnomem: none" false) == "exit 1"

/-! ## Another thread's `noalias` parameter judges the library's store

The library's store into the object is an access to its block (`Libc.errnoStore`), which another
thread's `noalias` parameter on that block judges as any other (`checkForeign`): LangRef's
"This restriction also applies to accesses from other threads" (`LangRef c46feed:1523-1527`). -/

/-- How a registry run of `src` (linked) under `sched` ended, UB's message in place of `ub in i`. -/
def runWhyR (src : String) (sched : Nat → Nat) : String :=
  match modOf src true with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreadsR {} m f [] (porc sched []) with
    | .ret _ (.error (_, .err (.ub why)), _) => why
    | .ret l (r, k) => describe r k l
    | .div _ => "diverges"

/-- The sampled schedules: `main` first, or the child first, for `k` pool steps, then round
robin. -/
def scheds : List (Nat → Nat) :=
  (List.range 16).map (fun k n => if n < k then 0 else n) ++
  (List.range 16).map (fun k n => if n < k then 1 else n)

/-- The verdicts of `src` over the registry on every sampled schedule, without repetition. -/
def verdicts (src : String) : List String :=
  (scheds.map (runWhyR src)).eraseDups

/-- The child calls `f(p)`, `p` the main thread's object and `pa` the parameter's attributes,
which stores `0` through it. Then `strtol` overflows in the main thread, which stores `ERANGE` into
its object; the main thread does not read the object itself. With `during`, `f` signals the main
thread and waits for its answer, so the store comes during the call in every schedule. Otherwise
`f` returns, and the child sets a flag with ordering `st` that the main thread waits for with
ordering `ld` before `strtol`, so the store comes after the exit in every schedule. -/
def foreignSrc (pa : String) (during : Bool) (st ld : String := "monotonic") : String :=
  decls ++ s!"
declare i64 @strtol(ptr, ptr, i32)
@s = private constant [21 x i8] c\"99999999999999999999\\00\"
@flag = global i32 0
@back = global i32 0
define void @f(ptr {pa} %p) \{
entry:
  store i32 0, ptr %p, align 4
" ++ (if during then "  store atomic i32 1, ptr @flag monotonic, align 4
  br label %wait
wait:
  %b = load atomic i32, ptr @back monotonic, align 4
  %bz = icmp eq i32 %b, 0
  br i1 %bz, label %wait, label %done
done:
" else "") ++ s!"  ret void
}
define ptr @worker(ptr %arg) \{
  call void @f(ptr %arg)
" ++ (if during then "" else s!"  store atomic i32 1, ptr @flag {st}, align 4\n") ++ s!"  ret ptr null
}
define i32 @main() \{
entry:
  %t = alloca i64
  %me = call ptr @__errno_location()
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %me)
  br label %wait
wait:
  %i = load atomic i32, ptr @flag {ld}, align 4
  %z = icmp eq i32 %i, 0
  br i1 %z, label %wait, label %go
go:
  %n = call i64 @strtol(ptr @s, ptr null, i32 10)
  store atomic i32 1, ptr @back monotonic, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}"

-- During the child's call, the store breaks its parameter's `noalias`: UB in the main thread.
#guard verdicts (foreignSrc "noalias" true) ==
  ["noalias: a byte modified and accessed both through the parameter and not, one of them by \
    another thread during the call"]
-- After the call's exit, unordered with it (`monotonic`): UB too, judged against the ended call.
#guard verdicts (foreignSrc "noalias" false) ==
  ["noalias: a byte modified and accessed both through the parameter and not, one of them by \
    another thread during the call"]
-- Released and acquired, the exit happens before the store: defined.
#guard verdicts (foreignSrc "noalias" false "release" "acquire") == ["exit 0"]
-- Without `noalias`, defined in every case.
#guard verdicts (foreignSrc "" true) == ["exit 0"]
#guard verdicts (foreignSrc "" false) == ["exit 0"]

/-! ## Modules without an object -/

/-- A child that writes a global, in a module that does not reach `errno`. -/
def plainSrc : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
@g = global i32 0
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

-- The link adds no object, and the child starts at its start routine as before.
#guard runPool plainSrc == "exit 42"

-- Unlinked, `errno` has no object in any thread: `__errno_location` is `unsupported` in the child.
#guard (runPool initialSrc (link := false)).startsWith "unsupported in "

/-! ## The setup control a spawn starts -/

/-- **A spawned child's setup has a step's shape**: it only gives the start routine's call, and its
first step (`initStep`) allocates its object, reads, then writes (`CtlLog`, `initStep_appends`). -/
example {pk : Pick} (ct : CallTarget) (t : Tid) :
    CtlLog (pk := pk) (.init (pure ct)) ∧
      (haveI : Who := Who.ofTid t; LogS Shp.sh (initStep (H := GMem pk) (pure ct))) :=
  ⟨fun _ => LogAt.pure _ (Shp.le_of_ble rfl),
    initStep_appends (fun _ => LogAt.pure _ (Shp.le_of_ble rfl))⟩

end LLVM2Lean.Tests.IR.Concurrency.ErrnoThreads
