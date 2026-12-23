import LLVM2Lean.Tests.IR.Concurrency.ThreadSync
import LLVM2Lean.IR.Concurrency.ThreadExec
import LLVM2Lean.IR.Concurrency.Bind.Lawful

/-!
# The registry of initialised synchronisation objects (`SyncObjects/Registry.lean`)

The heap with the registry (`WithReg`, `Reg.objs`) decides what an object's words cannot tell
(POSIX `pthread_mutex_init`, `pthread_mutex_lock`, `pthread_mutex_destroy`, XSH 2.9.9): an
initialisation of a live object, a use of one never initialised, of a copy or of a destroyed one.
An object never initialised whose words are all zero is read as a static initialiser
(`sync-zero-initialiser`, `syncZeroReading`). The registry runs in a module of one thread too
(`runThreadsR` from the module's `spawns`, as the interpreter runs every threaded module), and over
the whole memory without it (`runPoolMem`) the same programs end as the protocols alone decide.

The order of a call's answers: the registry's UB, then the step's (its access, its protocol), then
the `unsupported` answers (the call's `memory(...)`, its attribute, a registry that cannot tell).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.SyncRegistry

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread
open LLVM2Lean.Tests.IR.Concurrency.ThreadSync (decls runPoolOnes)

/-- Elaborate `src` and find `main`. -/
def load (src : String) : Except String (Module × FnId) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  pure (m, f)

/-- The end of an executable pool run, with the message of a UB or an `unsupported` answer: as the
pool's run ends (`describe`), `timeout` when the fuel ran out, `diverges` when a step did. -/
def haltOut {X σ μ C : Type} :
    Exec.Halt (Ev Event Empty) X (Concurrency.Out σ μ Outcome Event C Ret) → String
  | .done _ (.error (i, .err (.ub w)), _) => s!"ub in {i.enc}: {w}"
  | .done _ (.error (i, .err (.unsupported w)), _) => s!"unsupported in {i.enc}: {w}"
  | .done l (r, k) => describe l.toList r k
  | .outOfFuel .. => "timeout"
  | .stuck _ => "diverges"

/-- Run `main` of `src` over the registry under `sched`, as the interpreter does (`runPoolRNL`,
200000 pool steps): its end (`haltOut`); a wait nothing can end stops, as the pool's deadlock
(`loneWait`). -/
def runR (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match load src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    haltOut (runPoolRNL {} m (porc sched) 200000 (threadsInitR (entrySetup m f []) m.spawns))

/-! The compiler specialises the thread step at `GMem pickSC` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pickSC`, as the main thread (compilation staged). -/
def scMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pickSC` (compilation staged). -/
def scSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pickSC)) :
    MG (GMem pickSC) (TCtlG (GMem pickSC) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pickSC` (compilation staged). -/
def scMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` over the guessing heap (`tprogG`, sequentially consistent choices): its
end, with the message of a UB or an `unsupported` answer. -/
def runG (src : String) : String :=
  match load src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc fun _ => 0)
        (gThreadsInit pickSC (entrySetup m f [])) with
    | .ret _ (.error (i, .err (.ub w)), _) => s!"ub in {i.enc}: {w}"
    | .ret _ (.error (i, .err (.unsupported w)), _) => s!"unsupported in {i.enc}: {w}"
    | .ret _ (.ok (), _) => "stop"
    | .ret _ (.error _, _) => "other"
    | .div _ => "diverges"

/-- The declarations of a module of one thread: no `pthread_create`. -/
def one : String := "
declare i32 @pthread_mutex_init(ptr, ptr)
declare i32 @pthread_mutex_destroy(ptr)
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
declare i32 @pthread_cond_init(ptr, ptr)
declare ptr @malloc(i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
@m = global [40 x i8] zeroinitializer, align 8
@m2 = global [40 x i8] zeroinitializer, align 8
@x = global [48 x i8] zeroinitializer, align 8
"

/-- The message of an initialisation of a live object of kind `k` by `f`. -/
def initLive (f k : String) : String :=
  s!"{f}: an initialised {k} (POSIX: initialising an initialised object is undefined)"

/-- The message of a use of an object never initialised, or of a copy. -/
def stray (f k : String) : String :=
  s!"{f}: not an initialised {k} (never initialised, or a copy: POSIX XSH 2.9.9)"

/-! ## An initialisation of a live object (POSIX `pthread_mutex_init`: "Attempting to initialize
an already initialized mutex results in undefined behavior") -/

/-- `init; init`, one thread: UB at the second. -/
def initInit : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_init(ptr @m, ptr null)
  ret i32 0
}"

#guard runR initInit == s!"ub in 0: {initLive "pthread_mutex_init" "mutex"}"
#guard runPoolMem initInit == "ret 0"

/-- `lock; init` of a static mutex: UB at the init (its first use registered it), though no unlock
follows; the protocols alone see nothing. -/
def lockInit : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_init(ptr @m, ptr null)
  ret i32 0
}"

#guard runR lockInit == s!"ub in 0: {initLive "pthread_mutex_init" "mutex"}"
#guard runPoolMem lockInit == "ret 0"

/-- An initialisation after `lifetime.end` and `lifetime.start` of the object's storage is a new
object's: defined (`WithReg.noteObjsEnd`). -/
def lifetimeReuse : String := one ++ "
define i32 @main() {
  %s = alloca [40 x i8], align 8
  call void @llvm.lifetime.start.p0(ptr %s)
  %a = call i32 @pthread_mutex_init(ptr %s, ptr null)
  call void @llvm.lifetime.end.p0(ptr %s)
  call void @llvm.lifetime.start.p0(ptr %s)
  %b = call i32 @pthread_mutex_init(ptr %s, ptr null)
  %c = call i32 @pthread_mutex_lock(ptr %s)
  %d = call i32 @pthread_mutex_unlock(ptr %s)
  call void @llvm.lifetime.end.p0(ptr %s)
  ret i32 0
}"

#guard runR lifetimeReuse == "ret 0"

/-! ## A use of an object never initialised, or of a copy (POSIX `pthread_mutex_lock`: "If mutex
does not refer to an initialized mutex object, the behavior ... is undefined"; XSH 2.9.9) -/

/-- A mutex in `malloc`ed memory, never initialised: its words are not zero (poison), UB at the
lock; the protocol alone compares against poison, `unsupported`. -/
def mallocLock : String := one ++ "
define i32 @main() {
  %p = call ptr @malloc(i64 40)
  %a = call i32 @pthread_mutex_lock(ptr %p)
  %b = call i32 @pthread_mutex_unlock(ptr %p)
  ret i32 0
}"

#guard runR mallocLock == s!"ub in 0: {stray "pthread_mutex_lock" "mutex"}"
#guard (runPoolMem mallocLock).startsWith "LLVM2Lean.IR.Outcome.unsupported"

/-- A copy of a mutex `main` holds, unlocked through the copy: UB; the protocol alone reads the
copy's word, `main`'s owner word, and the unlock returns. -/
def copyHeld : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  call void @llvm.memcpy.p0.p0.i64(ptr @m2, ptr @m, i64 40, i1 false)
  %b = call i32 @pthread_mutex_unlock(ptr @m2)
  ret i32 0
}"

#guard runR copyHeld == s!"ub in 0: {stray "pthread_mutex_unlock" "mutex"}"
#guard runPoolMem copyHeld == "ret 0"

/-- A copy of a static mutex never used has zero words: read as a static initialiser
(`sync-zero-initialiser`), defined. So is a static mutex used without `pthread_mutex_init`. -/
def copyZero : String := one ++ "
define i32 @main() {
  call void @llvm.memcpy.p0.p0.i64(ptr @m2, ptr @m, i64 40, i1 false)
  %a = call i32 @pthread_mutex_lock(ptr @m2)
  %b = call i32 @pthread_mutex_unlock(ptr @m2)
  %c = call i32 @pthread_mutex_lock(ptr @m)
  %d = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard runR copyZero == "ret 0"

/-- Words written by the program, not zero, never initialised: UB at the lock; the protocol alone
reads the word as another thread's owner word and blocks for good. -/
def strayWord : String := one ++ "
define i32 @main() {
  store i64 5, ptr @m
  %a = call i32 @pthread_mutex_lock(ptr @m)
  ret i32 0
}"

#guard runR strayWord == s!"ub in 0: {stray "pthread_mutex_lock" "mutex"}"

/-- A condition variable used as a mutex: UB (not an initialised mutex); a mutex initialised over a
live condition variable reuses its storage, which POSIX does not address: `unsupported`. -/
def condAsMutex : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_cond_init(ptr @x, ptr null)
  %b = call i32 @pthread_mutex_lock(ptr @x)
  ret i32 0
}"

#guard runR condAsMutex ==
  "ub in 0: pthread_mutex_lock: not an initialised mutex (a live condition variable)"

def mutexOverCond : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_cond_init(ptr @x, ptr null)
  %b = call i32 @pthread_mutex_init(ptr @x, ptr null)
  ret i32 0
}"

-- The initialisation now reads the kind word after its store (`FVM.SyncObjects.Mutex.init`), which
-- the condition variable's record (`1`) makes the recursive type's.
#guard runR mutexOverCond == "unsupported in 0: a mutex whose kind word is 1, of a type the semantics does not model"

/-! ## A use of a destroyed object (POSIX `pthread_mutex_destroy`: "the results of otherwise
referencing the object after it has been destroyed are undefined") -/

/-- Destroyed, then zeroed by the program and locked: UB; the protocol alone reads a free mutex. -/
def destroyedZeroed : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_destroy(ptr @m)
  call void @llvm.memset.p0.i64(ptr @m, i8 0, i64 40, i1 false)
  %c = call i32 @pthread_mutex_lock(ptr @m)
  %d = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard runR destroyedZeroed == "ub in 0: pthread_mutex_lock: a destroyed mutex"
#guard runPoolMem destroyedZeroed == "ret 0"

/-- Destroyed and initialised again: defined ("A destroyed mutex object can be reinitialized"). -/
def reinit : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_destroy(ptr @m)
  %c = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %d = call i32 @pthread_mutex_lock(ptr @m)
  %e = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard runR reinit == "ret 0"

/-! ## The order of a call's answers -/

/-- A relock under a call-site `memory(argmem: write)`, which excludes the read of the object (the
call's `unsupported` answer, `threadPending`): the relock's UB comes first. -/
def relockUnder : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_lock(ptr @m) memory(argmem: write)
  ret i32 0
}"

#guard runR relockUnder ==
  "ub in 0: pthread_mutex_lock: the calling thread holds the mutex already"

/-- An initialisation of a live mutex under a call-site `memory(argmem: readwrite)`, which excludes
the `errno` write the call may make, and with an attribute object (each `unsupported`): the
registry's UB comes first. -/
def initUnder : String := one ++ "
@attr = global [8 x i8] zeroinitializer, align 8
define i32 @main() {
  %a = call i32 @pthread_mutex_init(ptr @m, ptr null)
  %b = call i32 @pthread_mutex_init(ptr @m, ptr @attr) memory(argmem: readwrite)
  ret i32 0
}"

#guard runR initUnder == s!"ub in 0: {initLive "pthread_mutex_init" "mutex"}"

/-- The same initialisation, once: no UB, so the call's own `unsupported` answer. -/
def initOnceUnder : String := one ++ "
define i32 @main() {
  %b = call i32 @pthread_mutex_init(ptr @m, ptr null) memory(argmem: readwrite)
  ret i32 0
}"

#guard (runR initOnceUnder).startsWith "unsupported in 0: memory(...): @pthread_mutex_init may set errno"

/-- Over the guessing heap, whose thread part cannot tell what the other threads initialised, nor
a mutex's type (it reads no kind word, `syncKindLate`): a mutex use is `unsupported` before its
step, an initialisation or a destruction after it, a condition-variable call after it. -/
def relock : String := one ++ "
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_mutex_lock(ptr @m)
  ret i32 0
}"

#guard (runG relock).startsWith "unsupported in 0: pthread_mutex_lock: whether the object is"
#guard (runG initInit).startsWith "unsupported in 0: pthread_mutex_init: whether the object is"

/-- An unlock of a mutex `main` does not hold: UB for the default type, an error for a recursive or
error-checking one (POSIX `pthread_mutex_lock`), which the guessing heap cannot tell apart:
`unsupported` before the step. -/
def unlockFree : String := one ++ "
define i32 @main() {
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret i32 0
}"

#guard (runG unlockFree).startsWith
  "unsupported in 0: pthread_mutex_unlock: whether the object is"

/-- A destruction's step comes before the guessing heap's answer: of a mutex in `malloc`ed memory,
which the step reads as poison, UB. -/
def destroyPoison : String := one ++ "
define i32 @main() {
  %p = call ptr @malloc(i64 40)
  %d = call i32 @pthread_mutex_destroy(ptr %p)
  ret i32 0
}"

#guard runG destroyPoison == "ub in 0: a synchronisation object holds poison"

/-! ## A failing `pthread_create`'s `*t` (judged where it is written) -/

/-- A failing `pthread_create` under a call-site `noreturn` and `memory(argmem: read, ...)`: it
returns (`EAGAIN`), UB under `noreturn`, before the `unsupported` answer of the `*t` write it may
make but need not, which `argmem` excludes (both at the answer step). -/
def createFailsNoreturn : String := decls ++ "
define ptr @worker(ptr %arg) {
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null) noreturn memory(argmem: read, inaccessiblemem: readwrite, errnomem: readwrite)
  ret i32 %r
}"

#guard runPoolOnes createFailsNoreturn == "ub in 0"
#guard (runPoolOnes (createFailsNoreturn.replace ") noreturn memory" ") memory")).startsWith
  "LLVM2Lean.IR.Outcome.unsupported"

/-! ## An object through a pointer without provenance (`syncObj`, `Mem.noprovAccess`)

The address alone decides two cases, which stay UB: address 0 and an address the object's alignment
(8) does not divide (an aligned object of 8 bytes never wraps past the top). Otherwise the
object the pointer is based on is not tracked: `unsupported`, after the other object's note
(`pthread_cond_wait`). -/

/-- `pthread_mutex_lock` through `inttoptr` of the address `a`. -/
def noprovLock (a : String) : String := one ++ "
define i32 @main() {
  %q = inttoptr i64 " ++ a ++ " to ptr
  %r = call i32 @pthread_mutex_lock(ptr %q)
  ret i32 %r
}"

#guard runR (noprovLock "0") == "ub in 0: pthread_mutex_lock: null pointer dereference"
#guard runR (noprovLock "4100") == "ub in 0: pthread_mutex_lock: misaligned access"
#guard (runR (noprovLock "4096")).startsWith
  "unsupported in 0: poison argument, or pointer without provenance, to @pthread_mutex_lock"

/-- `pthread_cond_wait` on a condition variable through `inttoptr 4096` and the mutex `@m`, destroyed
first when `destroy`. -/
def noprovWait (destroy : Bool) : String := one ++ "
declare i32 @pthread_cond_wait(ptr, ptr)
define i32 @main() {
  %i = call i32 @pthread_mutex_init(ptr @m, ptr null)
" ++ (if destroy then "  %d = call i32 @pthread_mutex_destroy(ptr @m)\n" else "") ++ "  %c = inttoptr i64 4096 to ptr
  %r = call i32 @pthread_cond_wait(ptr %c, ptr @m)
  ret i32 %r
}"

-- The destroyed mutex's UB comes first; with a live mutex the condition variable is `unsupported`.
#guard (runR (noprovWait true)).startsWith "ub in 0: pthread_cond_wait"
#guard (runR (noprovWait false)).startsWith
  "unsupported in 0: poison argument, or pointer without provenance, to @pthread_cond_wait"

/-! ## A condition variable a call initialised (`FVM.SyncObjects.Cond.init`, `Cond.initRecord`)

`pthread_cond_init` stores `0` over the counter and the count, then withdraws the record of the
latest waiter (`Cond.withdrawn`, `1`, the `i32` 16 bytes into the object). So a condition variable
a call initialised is not all zero, and the registry tells a copy of it from a static initialiser;
and no record from before the initialisation is read as a waiter's. -/

/-- `runR` over the whole memory without the registry (`runPoolNL`): the protocols alone. -/
def runM (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match load src with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    haltOut (runPoolNL {} m (porc sched) 200000 (threadsInit (entrySetup m f [])))

/-- The declarations of the condition-variable programs of one thread. -/
def oneCond : String := one ++ "
declare i32 @pthread_cond_wait(ptr, ptr)
declare i32 @pthread_cond_signal(ptr)
@x2 = global [48 x i8] zeroinitializer, align 8
"

/-- The record word after an initialisation over a word the program wrote: withdrawn, `1` (before
the record's withdrawal, the program's `6`). -/
def recordWord : String := oneCond ++ "
define i32 @main() {
  %p = getelementptr i8, ptr @x, i64 16
  store i32 6, ptr %p
  %a = call i32 @pthread_cond_init(ptr @x, ptr null)
  %v = load i32, ptr %p
  ret i32 %v
}"

#guard runR recordWord == "ret 1"
#guard runPoolMem recordWord == "ret 1"

/-- A copy of a condition variable (`init`: one a call initialised; otherwise a static one never
used), then signalled through the copy. -/
def copyCond (init : Bool) : String := oneCond ++ "
define i32 @main() {
" ++ (if init then "  %a = call i32 @pthread_cond_init(ptr @x, ptr null)\n" else "") ++ "
  call void @llvm.memcpy.p0.p0.i64(ptr @x2, ptr @x, i64 48, i1 false)
  %s = call i32 @pthread_cond_signal(ptr @x2)
  ret i32 0
}"

-- A copy of one a call initialised: UB (XSH 2.9.9), since its record word is not zero (before the
-- withdrawal its words were all zero, read as a static initialiser, and the signal returned).
#guard runR (copyCond true) == s!"ub in 0: {stray "pthread_cond_signal" "condition variable"}"
-- The control: a copy of a static one never used has zero words, read as a static initialiser
-- (`sync-zero-initialiser`); and the protocol alone signals either copy.
#guard runR (copyCond false) == "ret 0"
#guard runPoolMem (copyCond true) == "ret 0"
#guard runPoolMem (copyCond false) == "ret 0"

/-- A count of waiters the program wrote (`5`, the `i32` 4 bytes in) over a condition variable,
then a wait with a mutex the object does not name (`init`: after an initialisation). -/
def leftover (init : Bool) : String := oneCond ++ "
define i32 @main() {
" ++ (if init then "  %a = call i32 @pthread_cond_init(ptr @x, ptr null)\n" else "") ++ "
  %p = getelementptr i8, ptr @x, i64 4
  store i32 5, ptr %p
  %l = call i32 @pthread_mutex_lock(ptr @m)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @m)
  ret i32 0
}"

/-- The answer of a wait with another mutex that finds the latest waiter's record equal to the
counter. -/
def clashUB : String :=
  "pthread_cond_wait: another thread waits on the condition variable with another mutex"

/-- The answer of a wait with another mutex when no waiter counted is surely blocked. -/
def clashOut : String := "pthread_cond_wait: another thread counted as waiting on the condition \
  variable with another mutex, which may have been unblocked"

-- After an initialisation the record is withdrawn: no waiter counted is surely blocked, so the
-- wait is `unsupported` (without the withdrawal the zero record, from before the initialisation,
-- would equal the counter and make the wait UB).
#guard runR (leftover true) == s!"unsupported in 0: {clashOut}"
#guard runM (leftover true) == s!"unsupported in 0: {clashOut}"
-- The control: without the initialisation the zero record stands for a waiter that no signal has
-- woken, and the wait is UB (the registry's UB first: the words are not zero).
#guard runM (leftover false) == s!"ub in 0: {clashUB}"
#guard runR (leftover false) == s!"ub in 0: {stray "pthread_cond_wait" "condition variable"}"


/-! ## A wait counts itself before it reads the counter (`FVM.SyncObjects.Cond.wait`, `Cond.read`)

A worker takes `@m` and waits on `@c` until `@flag` is set; `main` initialises `@c`, starts the
worker, signals, then `mid`, then sets the flag under `@m` and signals again. A destruction or an
initialisation in `mid` that falls inside the worker's wait used to reach a waiter that had read the
counter but not yet counted itself: the counter set back to `0`, then brought back to the value the
waiter read by the second signal, left it blocked for good with no fault (`stop`), a lost wake-up
POSIX does not allow on a run it defines and leaves undefined on these. The schedules run `main` for
`a` pool steps, the worker for `b` (`twoPhase`). -/

/-- The schedule that runs the main thread for `a` pool steps, the thread at index `1` among those
that can move for `b` steps, then the first that can move. -/
def twoPhase (a b : Nat) : Nat → Nat := fun n => if n < a then 0 else if n < a + b then 1 else 0

/-- The worker and `main`, with `mid` between `main`'s two signals. -/
def signalAround (mid : String) : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@c = global [48 x i8] zeroinitializer, align 8
@flag = global i32 0
define ptr @worker(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m)
  br label %check
check:
  %f = load i32, ptr @flag
  %z = icmp eq i32 %f, 0
  br i1 %z, label %wait, label %out
wait:
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m)
  br label %check
out:
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %i0 = call i32 @pthread_cond_init(ptr @c, ptr null)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %s1 = call i32 @pthread_cond_signal(ptr @c)
" ++ mid ++ "
  %l = call i32 @pthread_mutex_lock(ptr @m)
  store i32 1, ptr @flag
  %s2 = call i32 @pthread_cond_signal(ptr @c)
  %u = call i32 @pthread_mutex_unlock(ptr @m)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 7
}"

/-- A destruction and an initialisation between the signals. -/
def reinitSignal : String := signalAround "
  %d = call i32 @pthread_cond_destroy(ptr @c)
  %i = call i32 @pthread_cond_init(ptr @c, ptr null)"

/-- The answer of a destruction that finds waiters counted when none is surely blocked. -/
def destroyOut : String :=
  "pthread_cond_destroy: threads counted as waiting, which may have been unblocked"

-- The worker counted, then the destruction: it finds the waiter counted and the record withdrawn,
-- so `unsupported` (it was `stop`: the worker had read the counter, the destruction found no
-- waiter, the initialisation zeroed the counter, the second signal brought it back).
#guard runR reinitSignal (twoPhase 16 12) == s!"unsupported in 0: {destroyOut}"
#guard runM reinitSignal (twoPhase 16 12) == s!"unsupported in 0: {destroyOut}"
-- No lost wake-up on the schedules that lost it before (`b = 12` and `a + b = 44`, `a` from 5 to
-- 19), with the registry and without.
#guard (List.range 15).all fun k =>
  [twoPhase (5 + k) 12, twoPhase (5 + k) (39 - k)].all fun s =>
    runR reinitSignal s != "stop" && runM reinitSignal s != "stop"
-- The control: the destruction and the initialisation before the wait, which the second signal
-- ends.
#guard runR reinitSignal (twoPhase 38 20) == "exit 7"

/-- An initialisation alone between the signals. -/
def initSignal : String := signalAround "
  %i = call i32 @pthread_cond_init(ptr @c, ptr null)"

-- Without the registry, the initialisation between the wait's count and its read zeroes the count,
-- which the waiter finds at its return: UB (it was `stop`).
#guard runM initSignal (twoPhase 17 12) ==
  "ub in 1: pthread_cond_wait: the condition variable was initialised during the wait"
-- After the read too: the waiter is in the condition variable's queue, the second signal wakes it,
-- and it finds the count zeroed at its return: UB (it was `stop`, a lost wake-up: the
-- initialisation and the second signal brought the counter back to the value the waiter read).
#guard [twoPhase 17 13, twoPhase 17 14].all fun s => runM initSignal s ==
  "ub in 1: pthread_cond_wait: the condition variable was initialised during the wait"
-- Over the registry, the initialisation of a live condition variable is UB at the call.
#guard runR initSignal (twoPhase 17 12) ==
  s!"ub in 0: {initLive "pthread_cond_init" "condition variable"}"
#guard runR initSignal (twoPhase 17 13) ==
  s!"ub in 0: {initLive "pthread_cond_init" "condition variable"}"


/-! ## A wait with another mutex reads the counter after the record (`Cond.clashCounter`)

`@a` waits on `@c` with `@m1` and blocks, recording the counter `0`; `@w` waits on `@c` with `@m2`;
`main` signals (the counter becomes `2`) and waits with `@m1`, recording `2`, and blocks. When `@w`
read the counter before the signal and finds the binding to `@m1` after `main` blocked, the latest
waiter's record (`2`) differs from the counter `@w` began at (`0`) but equals the counter now:
`main` is blocked with another mutex, which POSIX leaves undefined. The verdict used to compare the
record with the counter at the wait's start only, and was `unsupported` there. -/

/-- The three threads. -/
def clash3 : String := decls ++ "
@c = global [48 x i8] zeroinitializer, align 8
@m1 = global [40 x i8] zeroinitializer, align 8
@m2 = global [40 x i8] zeroinitializer, align 8
@fa = global i32 0
@fw = global i32 0
define ptr @a(ptr %arg) {
  %l = call i32 @pthread_mutex_lock(ptr @m1)
  store atomic i32 1, ptr @fa seq_cst, align 4
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m1)
  %u = call i32 @pthread_mutex_unlock(ptr @m1)
  ret ptr null
}
define ptr @w(ptr %arg) {
  %l = call i32 @pthread_mutex_lock(ptr @m2)
  store atomic i32 1, ptr @fw seq_cst, align 4
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m2)
  %u = call i32 @pthread_mutex_unlock(ptr @m2)
  ret ptr null
}
define i32 @main() {
entry:
  %t1 = alloca i64
  %t2 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @a, ptr null)
  br label %spin1
spin1:
  %x = load atomic i32, ptr @fa seq_cst, align 4
  %ok = icmp eq i32 %x, 1
  br i1 %ok, label %go1, label %spin1
go1:
  %l1 = call i32 @pthread_mutex_lock(ptr @m1)
  %u1 = call i32 @pthread_mutex_unlock(ptr @m1)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @w, ptr null)
  br label %spin2
spin2:
  %y = load atomic i32, ptr @fw seq_cst, align 4
  %ok2 = icmp eq i32 %y, 1
  br i1 %ok2, label %go2, label %spin2
go2:
  %l2 = call i32 @pthread_mutex_lock(ptr @m1)
  %s = call i32 @pthread_cond_signal(ptr @c)
  %v = call i32 @pthread_cond_wait(ptr @c, ptr @m1)
  ret i32 9
}"

/-- The schedule that runs the main thread for `a` pool steps, the thread at index `1` among those
that can move for `b`, the first that can move for `c`, then each in turn. -/
def threePhase (a b c : Nat) : Nat → Nat :=
  fun n => if n < a then 0 else if n < a + b then 1 else if n < a + b + c then 0 else n

-- `@w` paused between its read of the counter and its binding while `main` signals and blocks:
-- UB (it was `unsupported`), with the registry and without.
#guard (List.range 3).all fun k =>
  runR clash3 (threePhase 3 (44 + k) 100) == s!"ub in 2: {clashUB}" &&
    runM clash3 (threePhase 3 (44 + k) 100) == s!"ub in 2: {clashUB}"
-- UB on the schedules around them too.
#guard (List.range 12).all fun k =>
  runR clash3 (threePhase 3 (38 + k) 100) == s!"ub in 2: {clashUB}"

/-- A count of waiters the program wrote and a signal, then a wait with a mutex the object does not
name: the zero record equals neither the counter the wait began at nor the counter now. -/
def leftoverSignalled : String := oneCond ++ "
define i32 @main() {
  %p = getelementptr i8, ptr @x, i64 4
  store i32 5, ptr %p
  %s = call i32 @pthread_cond_signal(ptr @x)
  %l = call i32 @pthread_mutex_lock(ptr @m)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @m)
  ret i32 0
}"

-- The control: a signal since the latest waiter recorded, none surely blocked, `unsupported`.
#guard runM leftoverSignalled == s!"unsupported in 0: {clashOut}"

/-! ## A signal wakes one waiter, a broadcast every one

Two workers wait on a flag under the mutex; `main` sets it and calls `pthread_cond_signal` or
`pthread_cond_broadcast` once, then joins both (`FVM.SyncObjects.Cond.signal`: the queue's notify
wakes one waiter for a signal, which the signalling thread's oracle picks, and every one for a
broadcast), not every waiter that has blocked, as a broadcast does. -/

/-- Two waiters on `@flag` and one call `call` from `main`, which then joins both. -/
def twoWaiters (call : String) : String := decls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@c = global [48 x i8] zeroinitializer, align 8
@flag = global i32 0
define ptr @worker(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m)
  br label %check
check:
  %f = load i32, ptr @flag
  %z = icmp eq i32 %f, 0
  br i1 %z, label %wait, label %out
wait:
  %w = call i32 @pthread_cond_wait(ptr @c, ptr @m)
  br label %check
out:
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
  %t1 = alloca i64
  %t2 = alloca i64
  %r1 = call i32 @pthread_create(ptr %t1, ptr null, ptr @worker, ptr null)
  %r2 = call i32 @pthread_create(ptr %t2, ptr null, ptr @worker, ptr null)
  %l = call i32 @pthread_mutex_lock(ptr @m)
  store i32 1, ptr @flag
  %s = call i32 @" ++ call ++ "(ptr @c)
  %u = call i32 @pthread_mutex_unlock(ptr @m)
  %i1 = load i64, ptr %t1
  %j1 = call i32 @pthread_join(i64 %i1, ptr null)
  %i2 = load i64, ptr %t2
  %j2 = call i32 @pthread_join(i64 %i2, ptr null)
  ret i32 7
}"

-- A signal after both workers blocked wakes one; `main`'s join of the other blocks for good, and the
-- run stops with threads blocked (it was `exit 7`: the signal woke both), with the registry and
-- without.
#guard (List.range 17).all fun a =>
  runM (twoWaiters "pthread_cond_signal") (twoPhase a 60) == "stop" &&
    runR (twoWaiters "pthread_cond_signal") (twoPhase a 60) == "stop"
-- Controls: a broadcast wakes both on every schedule; when `main` sets the flag before the workers
-- wait, a signal suffices.
#guard (List.range 24).all fun a =>
  runM (twoWaiters "pthread_cond_broadcast") (twoPhase a 60) == "exit 7" &&
    runR (twoWaiters "pthread_cond_broadcast") (twoPhase a 60) == "exit 7"
#guard (List.range 7).all fun k =>
  runM (twoWaiters "pthread_cond_signal") (twoPhase (17 + k) 60) == "exit 7"

/-! ## A mutex whose kind word is not zero (glibc's `_NP` static initialisers)

glibc x86-64 keeps a mutex's type in `__kind`, the `i32` 16 bytes into `pthread_mutex_t`
(`bits/struct_mutex.h`), which `PTHREAD_MUTEX_INITIALIZER` sets to `0` and
`PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP`, `PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP` and
`PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP` to `1`, `2` and `3` (`pthread.h`). The semantics reads the
word into the library's mutex kind (`syncMutexKind`): `2` is the error-checking kind, whose relock
returns `EDEADLK` and whose unlock by a thread that does not hold it `EPERM` (`pthread_mutex_lock`),
as does its condition wait by such a thread (`pthread_cond_wait`, `FVM.SyncObjects.Cond.waitStatus`),
over the registry (`runR`) and the whole memory (`runM`). `3`, the adaptive type, is FVM's mutex
that checks no owner (`FVM.SyncObjects.MutexKind.unchecked`), as glibc's code runs it (glibc 2.35
`nptl/pthread_mutex_lock.c:133-155`, `nptl/pthread_mutex_unlock.c:61-72, 92-94`): its relock blocks
for good, and its unlock or condition wait by a thread that does not hold it is `unsupported`,
under every schedule. A recursive
mutex (`1`) is `unsupported` at each use, before the step, and an initialisation over a kind word
that is not zero after its step (`syncKindWhy`, `syncKindLate`); the guessing heap (`runG`), which
reads no kind word, refuses every mutex use. -/

/-- The module: glibc's mutex type as Clang lays out a static initialiser of it (`@rec`, `@chk`,
`@ada`: the recursive, error-checking and adaptive initialisers; `@dft`: the default one), with the
declarations of `one`. -/
def kinds : String := "
%struct.__pthread_internal_list = type { ptr, ptr }
%struct.__pthread_mutex_s = type { i32, i32, i32, i32, i32, i16, i16, %struct.__pthread_internal_list }
" ++ one ++ "
declare i32 @pthread_mutex_trylock(ptr)
declare i32 @pthread_cond_wait(ptr, ptr)
@rec = global { %struct.__pthread_mutex_s } { %struct.__pthread_mutex_s { i32 0, i32 0, i32 0, i32 0, i32 1, i16 0, i16 0, %struct.__pthread_internal_list zeroinitializer } }, align 8
@chk = global { %struct.__pthread_mutex_s } { %struct.__pthread_mutex_s { i32 0, i32 0, i32 0, i32 0, i32 2, i16 0, i16 0, %struct.__pthread_internal_list zeroinitializer } }, align 8
@ada = global { %struct.__pthread_mutex_s } { %struct.__pthread_mutex_s { i32 0, i32 0, i32 0, i32 0, i32 3, i16 0, i16 0, %struct.__pthread_internal_list zeroinitializer } }, align 8
@dft = global { %struct.__pthread_mutex_s } { %struct.__pthread_mutex_s { i32 0, i32 0, i32 0, i32 0, i32 0, i16 0, i16 0, %struct.__pthread_internal_list zeroinitializer } }, align 8
"

/-- `kinds` with the body `body` of `main`, its mutex `@MX` replaced by `mx`. -/
def onKind (mx body : String) : String :=
  kinds ++ "define i32 @main() {\n" ++ body.replace "@MX" mx ++ "\n}"

/-- The call `f` on a mutex whose kind word is `v`. -/
def kindOf (f : String) (v : Nat) : String :=
  s!"{f}: a mutex whose kind word is {v} (glibc's __kind: 1, 2 and 3 are the recursive, \
    error-checking and adaptive static initialisers)"

/-- The message of a use by `f` of a mutex whose kind word is `v`, of a type the semantics does not
model. -/
def kindOut (f : String) (v : Nat) : String :=
  s!"{kindOf f v}, of a type the semantics does not model"

/-- The message of an initialisation over a kind word `v`. -/
def kindInit (v : Nat) : String :=
  s!"{kindOf "pthread_mutex_init" v}, initialised again: the semantics' pthread_mutex_init does \
    not write the kind word"

/-- A condition wait on `@x` with a mutex the thread does not hold, returning its status: UB for
the default type (the release's owner check), `EPERM` for an error-checking mutex
(`pthread_cond_wait`: "The mutex type is PTHREAD_MUTEX_ERRORCHECK ... and the current thread does
not own the mutex"). -/
def waitK (mx : String) : String := onKind mx "
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 %w"

/-- `src` with its mutex `@m`, zeroed, laid out as glibc's `PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP`
lays it out instead: its kind word (the `i32` at offset 16) `2`. -/
def errorcheckM (src : String) : String :=
  src.replace "@m = global [40 x i8] zeroinitializer, align 8"
    ("@m = global { [4 x i32], i32, [20 x i8] } " ++
      "{ [4 x i32] zeroinitializer, i32 2, [20 x i8] zeroinitializer }, align 8")

/-- `lock; lock`: UB for the default type, success for a recursive mutex, `EDEADLK` for an
error-checking one (POSIX `pthread_mutex_lock`'s table). -/
def relockK (mx : String) : String := onKind mx "
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_lock(ptr @MX)
  ret i32 %b"

/-- `lock; trylock` by the holder: `EBUSY` for the default type; for a recursive mutex "the mutex
lock count shall be incremented by one and the pthread_mutex_trylock() function shall immediately
return success". -/
def holderTry (mx : String) : String := onKind mx "
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_trylock(ptr @MX)
  ret i32 %b"

/-- `trylock; trylock`: the same, the first call a `trylock`. -/
def tryTry (mx : String) : String := onKind mx "
  %a = call i32 @pthread_mutex_trylock(ptr @MX)
  %b = call i32 @pthread_mutex_trylock(ptr @MX)
  ret i32 %b"

/-- An unlock of a free mutex: UB for the default type, an error for a recursive or error-checking
one ("If a thread attempts to unlock a mutex that it has not locked or a mutex which is unlocked, an
error shall be returned"). -/
def unlockK (mx : String) : String := onKind mx "
  %a = call i32 @pthread_mutex_unlock(ptr @MX)
  ret i32 %a"

/-- `pthread_mutex_init` over the static initialiser, then a lock and an unlock. -/
def initK (mx : String) : String := onKind mx "
  %i = call i32 @pthread_mutex_init(ptr @MX, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_unlock(ptr @MX)
  ret i32 %b"

/-- A destruction of the free static mutex: POSIX answers it the same for every type. -/
def destroyK (mx : String) : String := onKind mx "
  %d = call i32 @pthread_mutex_destroy(ptr @MX)
  ret i32 %d"

-- A relock of a recursive static mutex: `unsupported` at the first lock, over every heap, not UB at
-- the second lock.
#guard runR (relockK "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_lock" 1}" &&
  runM (relockK "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_lock" 1}" &&
  (runG (relockK "@rec")).startsWith "unsupported in 0: pthread_mutex_lock: whether the object is"
/-- The answer to an unlock of an adaptive mutex by a thread that does not hold it
(`FVM.SyncObjects.Mutex.uncheckedEnd`). -/
def adaUnlockOut : String :=
  "pthread_mutex_unlock: a mutex that checks no owner, which the calling thread does not hold; \
    glibc releases it, after which its count of users, which a destruction reads, may disagree \
    with the mutex, and a later lock may fail its owner assertion"

/-- The answer to a condition wait with an adaptive mutex by a thread that does not hold it
(`FVM.SyncObjects.Cond.waitStatus`). -/
def adaWaitOut : String :=
  "pthread_cond_wait: a mutex that checks no owner, which the calling thread does not hold; glibc \
    releases it unchecked and retakes it uncounted, after which its count of users, which a \
    destruction reads, may disagree with the mutex, and a later lock may fail its owner assertion"

-- An adaptive static mutex checks no owner (`FVM.SyncObjects.MutexKind.unchecked`, as glibc's code
-- runs it): its relock blocks for good (it was UB at the second lock), the lone thread's wait read as
-- the pool's deadlock (`stop`, `loneWait`), the holder's `trylock` `EBUSY` (`ret 16`), an unlock of it free and a condition
-- wait with it free `unsupported` (they were UB: glibc releases it, and its count of users, which a
-- destruction reads, is then off, so a destruction returns `EBUSY`, and a lock may fail glibc's
-- owner assertion), over the registry and the
-- whole memory; over the guessing heap, `unsupported` for the heap's reason. An initialisation over
-- its kind word stays `unsupported` after its step, as for every kind word other than `0`: whether
-- the object was initialised statically (UB) the IR does not tell.
#guard runR (relockK "@ada") == "stop" && runM (relockK "@ada") == "stop" &&
  runR (holderTry "@ada") == "ret 16" && runM (tryTry "@ada") == "ret 16" &&
  runR (unlockK "@ada") == "ret 0" && runM (unlockK "@ada") == "ret 0" &&
  runR (waitK "@ada") == "stop" &&
  (runG (relockK "@ada")).startsWith "unsupported in 0: pthread_mutex_lock: whether the object is"
#guard runR (initK "@ada") == s!"unsupported in 0: {kindInit 3}"
-- Its holder's unlocks return `0` and free it, so it is taken again; destroyed free, `0`.
#guard runR (onKind "@ada" "
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_unlock(ptr @MX)
  %c = call i32 @pthread_mutex_lock(ptr @MX)
  %d = call i32 @pthread_mutex_unlock(ptr @MX)
  %e = add i32 %b, %d
  ret i32 %e") == "ret 0"
#guard runR (destroyK "@ada") == "ret 0"
-- A condition wait that no signal can end, in a module of one thread: the semantics' run never ends,
-- and the driver stops at the lone wait, as the pool stops at a deadlock (`stop`), over the registry
-- and the whole memory.
#guard runR (onKind "@dft" "
  %i = call i32 @pthread_cond_init(ptr @x, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 %w") == "stop"
#guard runM (onKind "@dft" "
  %i = call i32 @pthread_cond_init(ptr @x, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 %w") == "stop"

/-- Two threads and glibc's adaptive static mutex `@ada`: `worker` runs `w`, `main` runs `b` (its
thread's id slot `%t`), then starts the worker, joins it and returns `7`. -/
def adaTwo (w b : String) : String := decls ++ "
%struct.__pthread_internal_list = type { ptr, ptr }
%struct.__pthread_mutex_s = type { i32, i32, i32, i32, i32, i16, i16, %struct.__pthread_internal_list }
@ada = global { %struct.__pthread_mutex_s } { %struct.__pthread_mutex_s { i32 0, i32 0, i32 0, i32 0, i32 3, i16 0, i16 0, %struct.__pthread_internal_list zeroinitializer } }, align 8
define ptr @worker(ptr %arg) {
" ++ w ++ "
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
" ++ b ++ "
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 7
}"

/-- A lock and an unlock of `@ada`. -/
def adaPair : String := "
  %pa = call i32 @pthread_mutex_lock(ptr @ada)
  %pb = call i32 @pthread_mutex_unlock(ptr @ada)"

/-- A few schedules of two threads. -/
def adaScheds : List (Nat → Nat) := (List.range 6).map fun k n => (n * 7 + k) % 3

-- Under every schedule tried, over the registry and the whole memory: the worker's unlock of the
-- mutex `main` holds, `unsupported` in the worker (it was UB); the worker's relock, a deadlock
-- (`stop`, it was UB); each thread's lock and unlock, `exit 7`.
#guard adaScheds.all fun s =>
  let held := adaTwo "  %u = call i32 @pthread_mutex_unlock(ptr @ada)"
    "  %a = call i32 @pthread_mutex_lock(ptr @ada)"
  runR held s == "exit 7" && runM held s == "exit 7"
#guard adaScheds.all fun s =>
  let relock := adaTwo "  %a = call i32 @pthread_mutex_lock(ptr @ada)
  %b = call i32 @pthread_mutex_lock(ptr @ada)" ""
  runR relock s == "stop" && runM relock s == "stop"
#guard adaScheds.all fun s =>
  runR (adaTwo adaPair "") s == "exit 7" && runM (adaTwo adaPair "") s == "exit 7"
-- A relock of an error-checking static mutex: `EDEADLK` (`ret 35`), over the registry and the whole
-- memory (it was `unsupported` at the first lock); over the guessing heap, `unsupported`.
#guard runR (relockK "@chk") == "ret 35" && runM (relockK "@chk") == "ret 35"
#guard (runG (relockK "@chk")).startsWith
  "unsupported in 0: pthread_mutex_lock: whether the object is"
-- After an unlock, the registry holds the mutex (`known`): its kind is still read.
#guard runR (onKind "@chk" "
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_unlock(ptr @MX)
  %c = call i32 @pthread_mutex_lock(ptr @MX)
  %d = call i32 @pthread_mutex_lock(ptr @MX)
  ret i32 %d") == "ret 35"
-- The holder's `trylock` of a recursive static mutex (`EBUSY`, `ret 16`, before the kind word was
-- read): `unsupported` at the lock; with a `trylock` first, at it. Of an error-checking one: `EBUSY`
-- (it was `unsupported`).
#guard runR (holderTry "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_lock" 1}"
#guard runM (holderTry "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_lock" 1}"
#guard runR (tryTry "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_trylock" 1}"
#guard runM (tryTry "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_trylock" 1}"
#guard (runG (tryTry "@rec")).startsWith
  "unsupported in 0: pthread_mutex_trylock: whether the object is"
#guard runR (holderTry "@chk") == "ret 16" && runM (tryTry "@chk") == "ret 16"
-- An unlock of a free recursive static mutex: `unsupported`, before the
-- step; over the guessing heap, which reads no kind word, for its own reason. Of a free
-- error-checking one: `EPERM` (`ret 1`), the mutex left free, so a lock and
-- an unlock then succeed.
#guard runR (unlockK "@rec") == s!"unsupported in 0: {kindOut "pthread_mutex_unlock" 1}"
#guard (runG (unlockK "@rec")).startsWith
  "unsupported in 0: pthread_mutex_unlock: whether the object is"
#guard runR (unlockK "@chk") == "ret 1" && runM (unlockK "@chk") == "ret 1"
#guard runR (onKind "@chk" "
  %a = call i32 @pthread_mutex_unlock(ptr @MX)
  %b = call i32 @pthread_mutex_lock(ptr @MX)
  %c = call i32 @pthread_mutex_unlock(ptr @MX)
  %d = call i32 @pthread_mutex_unlock(ptr @MX)
  %e = add i32 %c, %d
  ret i32 %e") == "ret 1"
-- A condition wait with an error-checking static mutex the thread does not hold: `EPERM` (`ret 1`,
-- POSIX `pthread_cond_wait`; it was `unsupported` at the mutex's note), over the registry and the
-- whole memory, also once the registry holds the mutex; over the guessing heap, `unsupported`.
#guard runR (waitK "@chk") == "ret 1" && runM (waitK "@chk") == "ret 1"
#guard runR (onKind "@chk" "
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_unlock(ptr @MX)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 %w") == "ret 1"
#guard (runG (waitK "@chk")).startsWith
  "unsupported in 0: pthread_cond_wait: whether the object is"
-- The wait returned before it counted itself or touched the mutex: the condition variable is
-- destroyed with no waiter counted, and the mutex is free, so a lock and an unlock succeed.
#guard runR ("declare i32 @pthread_cond_destroy(ptr)\n" ++ onKind "@chk" "
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  %d = call i32 @pthread_cond_destroy(ptr @x)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_unlock(ptr @MX)
  %s = add i32 %d, %a
  %t = add i32 %s, %b
  %r = add i32 %t, %w
  ret i32 %r") == "ret 1"
-- A condition wait with a destroyed error-checking mutex: UB at the wait's load of the lock word,
-- without the registry (over it, the registry's UB comes first).
#guard runM (onKind "@chk" "
  %d = call i32 @pthread_mutex_destroy(ptr @MX)
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 %w") == "ub in 0: pthread_cond_wait: a destroyed mutex"
-- Controls: the holder's condition wait with an error-checking mutex is the default type's wait (it
-- was `unsupported` at the mutex's note): with two workers, a broadcast after both blocked wakes
-- both, and a signal one, with the registry and without. (A lone holder's wait that nothing
-- signals hangs, as a block in a module of one thread does, so no guard runs one.)
#guard errorcheckM (twoWaiters "pthread_cond_signal") != twoWaiters "pthread_cond_signal"
#guard (List.range 24).all fun a =>
  runM (errorcheckM (twoWaiters "pthread_cond_broadcast")) (twoPhase a 60) == "exit 7" &&
    runR (errorcheckM (twoWaiters "pthread_cond_broadcast")) (twoPhase a 60) == "exit 7"
-- A signal: every schedule ends with both workers woken or one blocked for good, and some with one
-- blocked (the signal woke one), with the registry and without.
#guard
  let ends := (List.range 17).map fun a =>
    (runR (errorcheckM (twoWaiters "pthread_cond_signal")) (twoPhase a 60),
      runM (errorcheckM (twoWaiters "pthread_cond_signal")) (twoPhase a 60))
  ends.all (fun (r, m) => ["stop", "exit 7"].contains r && ["stop", "exit 7"].contains m) &&
    ends.any (·.1 == "stop") && ends.any (·.2 == "stop")
-- An initialisation over a recursive or error-checking static initialiser (it was `ret 0`, and
-- `unsupported` for the recursive one): `unsupported` after the initialisation's step; whether the
-- object was initialised statically (UB) the IR does not tell.
#guard runR (initK "@rec") == "unsupported in 0: a mutex whose kind word is 1, of a type the semantics does not model"
#guard runM (initK "@rec") == "unsupported in 0: a mutex whose kind word is 1, of a type the semantics does not model"
#guard runR (initK "@chk") == s!"unsupported in 0: {kindInit 2}"
-- A copy of a recursive static mutex, free and unused: its words are zero and its kind word `1`.
#guard runR (onKind "@rec" "
  call void @llvm.memcpy.p0.p0.i64(ptr @m2, ptr @MX, i64 40, i1 false)
  %a = call i32 @pthread_mutex_lock(ptr @m2)
  ret i32 0") == s!"unsupported in 0: {kindOut "pthread_mutex_lock" 1}"

-- Controls. The default static initialiser, laid out as Clang does or as zero bytes, keeps the
-- default type's answers: a relock UB, a holder's `trylock` `EBUSY`, an unlock of a free mutex UB.
#guard ["@dft", "@m"].all fun mx =>
  runR (relockK mx) == "ub in 0: pthread_mutex_lock: the calling thread holds the mutex already" &&
    runM (relockK mx) == "ub in 0: pthread_mutex_lock: the calling thread holds the mutex already" &&
    runR (holderTry mx) == "ret 16" && runM (tryTry mx) == "ret 16" &&
    runR (unlockK mx) ==
      "ub in 0: pthread_mutex_unlock: the calling thread does not hold the mutex" &&
    runR (onKind mx "
  %w = call i32 @pthread_cond_wait(ptr @x, ptr @MX)
  ret i32 0") == "ub in 0: pthread_mutex_unlock: the calling thread does not hold the mutex" &&
    runR (initK mx) == "ret 0"
-- A destruction of a free static mutex is not refused, whatever its kind word.
#guard ["@rec", "@chk", "@ada", "@dft"].all fun mx => runR (destroyK mx) == "ret 0" &&
  runM (destroyK mx) == "ret 0"
-- A destroyed recursive static mutex initialised again by a call: glibc's `pthread_mutex_init`
-- writes the kind word, the semantics does not, so the initialisation is `unsupported` after its
-- step, not UB at the relock as if it had the default type.
#guard runR (onKind "@rec" "
  %d = call i32 @pthread_mutex_destroy(ptr @MX)
  %i = call i32 @pthread_mutex_init(ptr @MX, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_lock(ptr @MX)
  ret i32 0") == "unsupported in 0: a mutex whose kind word is 1, of a type the semantics does not model"
-- `pthread_mutex_init` with an attribute object, as a recursive attribute is passed: `unsupported`,
-- as before (`syncNoAttr`), after the step; the attribute functions are standard-library functions
-- the semantics does not run, `unsupported` at their call.
#guard runR (onKind "@m" "
  %t = alloca i32, align 4
  store i32 1, ptr %t
  %i = call i32 @pthread_mutex_init(ptr @MX, ptr %t)
  %a = call i32 @pthread_mutex_lock(ptr @MX)
  %b = call i32 @pthread_mutex_lock(ptr @MX)
  ret i32 0") == "unsupported in 0: pthread_mutex_init: an attribute object"
#guard (runR ((onKind "@m" "
  %t = alloca i32, align 4
  %r = call i32 @pthread_mutexattr_init(ptr %t)
  %s = call i32 @pthread_mutexattr_settype(ptr %t, i32 1)
  %i = call i32 @pthread_mutex_init(ptr @MX, ptr %t)
  ret i32 0").replace "define i32 @main" "declare i32 @pthread_mutexattr_init(ptr)
declare i32 @pthread_mutexattr_settype(ptr, i32)
define i32 @main")).startsWith "unsupported in 0: call to @pthread_mutexattr_init: a \
  standard-library function without built-in semantics"

/-! ## A `trylock` through a `readonly` parameter (`syncAcc`, `checkCasWrite`) -/

/-- `@try` calls `pthread_mutex_trylock` through its `readonly` parameter. The library's
compare-exchange (`syncCasI`) writes only when it succeeds (LangRef `cmpxchg`,
`LangRef c46feed:12711-12713`), so its write is judged then (`checkCasWrite`, in `syncAcc`): of a
mutex `main` holds it fails and writes nothing, and the call returns `EBUSY` (`ret 16`); of a free
one it writes through the parameter, UB (`:1830-1831`). -/
def tryReadonly (pre : String) : String := one ++ "
declare i32 @pthread_mutex_trylock(ptr)
define i32 @try(ptr readonly %p) {
  %r = call i32 @pthread_mutex_trylock(ptr %p)
  ret i32 %r
}
define i32 @main() {
" ++ pre ++ "
  %b = call i32 @try(ptr @m)
  ret i32 %b
}"

#guard runR (tryReadonly "  %a = call i32 @pthread_mutex_lock(ptr @m)") == "ret 16"
#guard runM (tryReadonly "  %a = call i32 @pthread_mutex_lock(ptr @m)") == "ret 16"
#guard (runR (tryReadonly "")).startsWith "ub in 0: readonly: a store through the parameter"
#guard (runM (tryReadonly "")).startsWith "ub in 0: readonly: a store through the parameter"

end LLVM2Lean.Tests.IR.Concurrency.SyncRegistry
