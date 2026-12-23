import LLVM2Lean.Tests.IR.Concurrency.ErrnoThreads
import LLVM2Lean.Tests.IR.Sem.Errno
import LLVM2Lean.IR.Concurrency.Bind.RuleRun

/-!
# Tests of `__libc_single_threaded` (`Start.dataSyms`, `singleFirst?`, `singleClear`)

glibc's flag (`<sys/single_threaded.h>`) is `1` at startup and `0` from the first `pthread_create`
on. The start link gives a declared `@__libc_single_threaded` the initialiser `1`; the first
`pthread_create` clears it in a step of its own, before the step that spawns, so that the parent
after the call and the child both read `0`, and the child's read does not race with the write.
libstdc++'s `shared_ptr` reads the flag before each count update (`__atomic_add_dispatch`, a
plain add while the process is single-threaded, an atomic one otherwise): unlinked, the flag is a
declaration's contents, a byte of the environment's (`0` at the zero oracle), so a copy may take
either add; linked, it counts `2`, and two threads that copy one after a thread creation both take
the atomic add, without a race.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.SingleThreaded

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency
open LLVM2Lean.Tests.IR.Concurrency.ErrnoThreads (runPool runPoolR modOf porc)
open LLVM2Lean.Tests.IR.Sem.Errno (runProg)

/-! ## One thread -/

/-- A load of the flag and a branch on it: `1` where it is `0`, `2` otherwise. -/
def loadSrc : String := "
@__libc_single_threaded = external global i8, align 1
define i32 @main() {
entry:
  %v = load i8, ptr @__libc_single_threaded, align 1
  %c = icmp eq i8 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}"

-- Linked (`runProg`, the interpreter's run), the flag is `1`; unlinked, the declaration's block
-- holds the environment's byte, `0` at the zero oracle, and the branch is defined.
#guard runProg loadSrc == "ret 2"
#guard runPool loadSrc (link := false) == "stop"

/-- **libstdc++'s count update** (`__gnu_cxx::__atomic_add_dispatch`, `ext/atomicity.h`): a plain
add while `__is_single_threaded()`, which reads the flag, an `acq_rel` atomic add otherwise. -/
def addDispatch : String := "
@__libc_single_threaded = external global i8, align 1
define void @add_dispatch(ptr %mem, i32 %val) {
entry:
  %f = load i8, ptr @__libc_single_threaded, align 1
  %single = icmp ne i8 %f, 0
  br i1 %single, label %plain, label %atomic
plain:
  %v = load i32, ptr %mem, align 4
  %n = add i32 %v, %val
  store i32 %n, ptr %mem, align 4
  ret void
atomic:
  %o = atomicrmw add ptr %mem, i32 %val acq_rel, align 4
  ret void
}"

/-- A `shared_ptr`'s use count, `1` at `make_shared`, a copy, then `use_count()`. -/
def copySrc : String := addDispatch ++ "
define i32 @main() {
  %c = alloca i32
  store i32 1, ptr %c
  call void @add_dispatch(ptr %c, i32 1)
  %u = load i32, ptr %c
  ret i32 %u
}"

-- Linked, `2`, as natively; unlinked, the environment's `0` takes the atomic add, defined.
#guard runProg copySrc == "ret 2"
#guard runPool copySrc (link := false) == "stop"

-- A definition of the flag, and a declaration of another type than `i8`, refuse the link.
#guard runProg "@__libc_single_threaded = global i8 1
define i32 @main() {
  ret i32 0
}" == "refused: a definition of __libc_single_threaded, the C library's object"
#guard (runProg "@__libc_single_threaded = external global i32
define i32 @main() {
  ret i32 0
}").startsWith "refused: the C library's data symbol"

/-! ## Thread creation -/

/-- The flag, the thread library, and `n` workers, the `i`th storing the flag it reads into
`@g<i>`. -/
def workers (n : Nat) : String := "
@__libc_single_threaded = external global i8, align 1
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
" ++ String.join ((List.range n).map fun i => s!"
@g{i} = global i8 7
define ptr @w{i}(ptr %arg) \{
  %v = load i8, ptr @__libc_single_threaded, align 1
  store i8 %v, ptr @g{i}
  ret ptr null
}")

/-- `main` reads the flag before its first `pthread_create` (call attributes `attrs`) and after
it, joins the thread, and returns `100 * before + 10 * after + the child's`. -/
def createSrc (attrs : String := "") : String := workers 1 ++ s!"
define i32 @main() \{
  %t = alloca i64
  %b = load i8, ptr @__libc_single_threaded, align 1
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @w0, ptr null) {attrs}
  %a = load i8, ptr @__libc_single_threaded, align 1
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %c = load i8, ptr @g0
  %b32 = zext i8 %b to i32
  %a32 = zext i8 %a to i32
  %c32 = zext i8 %c to i32
  %b100 = mul i32 %b32, 100
  %a10 = mul i32 %a32, 10
  %s1 = add i32 %b100, %a10
  %s = add i32 %s1, %c32
  ret i32 %s
}"

-- `1` before, `0` after, in the parent and in the child, whichever runs first.
#guard runPool (createSrc) == "exit 100"
#guard runPool (createSrc) (sched := fun n => n) == "exit 100"
#guard runPool (createSrc) (sched := fun n => n / 3) == "exit 100"
#guard runPoolR (createSrc) == "exit 100"

/-- The UB message of the linked run of `src`, or what it ended with otherwise. -/
def ubWhy (src : String) : String :=
  match modOf src true with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads {} m f [] (porc (fun _ => 0) []) with
    | .ret _ (.error (_, .err (.ub w)), _) => w
    | .ret _ (.error (_, .err e), _) => s!"{repr e}"
    | _ => "no UB"

/-- The call attributes that exclude writes to the module's globals (location kind `other`) only. -/
def noOther : String := "memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: readwrite)"

-- A call whose `memory(...)` excludes writes to the module's globals cannot clear the flag: UB.
#guard ubWhy (createSrc noOther) ==
  "memory(...): @pthread_create clears __libc_single_threaded, a write the call's memory(...) \
    excludes"
-- Without the flag the same call is defined.
#guard runPool ("
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @w(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null) " ++ noOther ++ "
  ret i32 %r
}") == "exit 0"

/-- `main` starts two workers, then joins both, and returns what they read, `10 * first +
second`. -/
def twoSrc : String := workers 2 ++ "
define i32 @main() {
  %t0 = alloca i64
  %t1 = alloca i64
  %r0 = call i32 @pthread_create(ptr %t0, ptr null, ptr @w0, ptr null)
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @w1, ptr null)
  %i0 = load i64, ptr %t0
  %j0 = call i32 @pthread_join(i64 %i0, ptr null)
  %i1 = load i64, ptr %t1
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %c0 = load i8, ptr @g0
  %c1 = load i8, ptr @g1
  %c032 = zext i8 %c0 to i32
  %c132 = zext i8 %c1 to i32
  %c10 = mul i32 %c032, 10
  %s = add i32 %c10, %c132
  ret i32 %s
}"

#guard runPool twoSrc == "exit 0"
#guard runPool twoSrc (sched := fun n => n) == "exit 0"

/-- A `shared_ptr` copied in a thread and in `main` after the thread's creation: the use count
ends at `3`. -/
def copyThreadsSrc : String := addDispatch ++ "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
@count = global i32 1
define ptr @w(ptr %arg) {
  call void @add_dispatch(ptr @count, i32 1)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  call void @add_dispatch(ptr @count, i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %u = load i32, ptr @count
  ret i32 %u
}"

#guard runPool copyThreadsSrc == "exit 3"
#guard runPool copyThreadsSrc (sched := fun n => n) == "exit 3"

/-- The data races of the linked run of `src` under schedule seed `N` (`rulePairs`). -/
def races (src : String) (N : Nat) : Option Nat :=
  match modOf src true with
  | .ok (m, f) => some (rulePairs (ruleAccs [] (pRun m f N 200000 []).2)).length
  | .error _ => none

-- No access races, under a few schedules: the flag is cleared once, before the first spawn (a
-- write after it, or at the second `pthread_create`, would race with a child's read).
#guard (List.range 4).all fun N => races (createSrc) N == some 0
#guard (List.range 4).all fun N => races twoSrc N == some 0
-- Both threads take the atomic add: the counts do not race either.
#guard (List.range 4).all fun N => races copyThreadsSrc N == some 0

end LLVM2Lean.Tests.IR.Concurrency.SingleThreaded
