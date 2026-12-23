import Interp

/-!
# The interpreter and the registry of initialised synchronisation objects

A module that declares a mutex or condition-variable function runs over the registry
(`Prepared.runPool`, `Module.threaded`), even without `pthread_create`, so `init; init` of one
mutex is UB, a relock of a static mutex whose kind word is `1` (recursive) `unsupported`
(`syncKindWhy`) and one whose kind word is `2` (error-checking) `EDEADLK` (`syncMutexKind`), a
condition wait with such a mutex the thread does not hold `EPERM` (`FVM.SyncObjects.Cond.waitStatus`);
and its assumptions report names `sync-zero-initialiser`, the reading of an
all-zero object never initialised (`declaresSyncObjects`, `syncZeroReading`).
-/

namespace LLVM2Lean.Tests.InterpCli.SyncObjects

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp LLVM2Lean.Frontend

/-- Run `src` as file `t.ll`, rendered. -/
def run (src : String) : String := (runFile 10000 "t.ll" src.toUTF8 .det).render

/-- The assumptions report of `src`, rendered. -/
def report (src : String) : String := (assumptions "t.ll" src.toUTF8).render

/-- `s` contains `frag`. -/
def has (s frag : String) : Bool := (s.splitOn frag).length > 1

/-- `init; init` of one mutex, in a module of one thread. -/
def initInit : String := "
declare i32 @pthread_mutex_init(ptr, ptr)
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_init(ptr @m, ptr null)
  ret i32 0
}
"

#guard has (run initInit) "\"verdict\": \"ub\""
#guard has (run initInit) "pthread_mutex_init: an initialised mutex"
-- The same module with the second initialisation on another mutex returns `0`.
#guard has (run (initInit.replace "%b = call i32 @pthread_mutex_init(ptr @m," "%b = call i32 @pthread_mutex_init(ptr @m2,"
  |>.replace "@m = global" "@m2 = global [40 x i8] zeroinitializer, align 8\n@m = global"))
  "\"verdict\": \"ret\", \"value\": 0"

/-- A relock of a static mutex laid out as glibc's `PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP` lays it
out, its kind word (the `i32` at offset 16) `1`. -/
def recRelock : String := "
declare i32 @pthread_mutex_lock(ptr)
@m = global { [4 x i32], i32, [20 x i8] } { [4 x i32] zeroinitializer, i32 1, [20 x i8] zeroinitializer }, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_lock(ptr @m)
  ret i32 0
}
"

-- `unsupported` at the first lock (`syncKindWhy`); with a zero kind word the relock is UB.
#guard has (run recRelock) "\"verdict\": \"unsupported\""
#guard has (run recRelock) "pthread_mutex_lock: a mutex whose kind word is 1"
#guard has (run (recRelock.replace "i32 1," "i32 0,")) "\"verdict\": \"ub\""
-- With the error-checking kind word `2`, the relock returns `EDEADLK` (`syncMutexKind`).
#guard has (run ((recRelock.replace "i32 1," "i32 2,").replace "ret i32 0" "ret i32 %b"))
  "\"verdict\": \"ret\", \"value\": 35"

/-- A condition wait with a static mutex whose kind word is `2` (error-checking), which the thread
does not hold. -/
def chkWait : String := "
declare i32 @pthread_cond_wait(ptr, ptr)
@m = global { [4 x i32], i32, [20 x i8] } { [4 x i32] zeroinitializer, i32 2, [20 x i8] zeroinitializer }, align 8
@c = global [48 x i8] zeroinitializer, align 8
define i32 @main() {
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m)
  ret i32 %w
}
"

-- The wait returns `EPERM` (`FVM.SyncObjects.Cond.waitStatus`); with a zero kind word it is UB.
#guard has (run chkWait) "\"verdict\": \"ret\", \"value\": 1"
#guard has (run (chkWait.replace "i32 2," "i32 0,")) "\"verdict\": \"ub\""

-- The label, with its note, for a module that declares a mutex function; not for one that does
-- not.
#guard has (report initInit) "\"sync-zero-initialiser\": \"a mutex or condition variable that no"
#guard has (report recRelock) "A mutex's kind word (glibc's __kind, the int at offset 16) gives its type"
#guard !has (report "define i32 @main() {\n  ret i32 0\n}\n") "sync-zero-initialiser"

end LLVM2Lean.Tests.InterpCli.SyncObjects
