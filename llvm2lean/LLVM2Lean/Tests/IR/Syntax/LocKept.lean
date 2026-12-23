import LLVM2Lean.IR.Syntax.LocKept
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Concurrency.ThreadLib
import LLVM2Lean.Tests.IR.Sem.NorecurseThreads

/-!
# Tests for `LLVM2Lean.IR.Syntax.LocKept`

The globals GlobalOpt keeps (`Module.keptGlobals`):

* kept by a volatile access, direct or through a `getelementptr`, a `select` or a phi, and by a
  volatile `llvm.memcpy`, as source or destination;
* kept by an update, `atomicrmw` or `cmpxchg`;
* kept as an argument of a `pthread_*` call, `pthread_create`'s thread argument included;
* not kept by plain or atomic accesses, by a call of a defined function (`c109a`, `inlined`, whose
  `-O2` build localizes both globals), by a declared function outside the thread library, by a
  store of the address, or by a non-volatile `llvm.memcpy`;
* not kept by a use in a function nothing calls, nor in a block nothing jumps to; kept by a use in a
  function whose address is passed to a declared function;
* only anchored uses count: not one behind a conditional branch, after a call of a defined function
  or after a division, nor one in a start routine passed after the anchored prefix ends; the
  corpus cases `c112a`-`c112c`, whose `-O2` builds localize `@G`, keep it no more;
* `condvar_bb` keeps nothing: its uses of the mutex and the condition variables sit in loops;
* the localization refusal's cases (`LLVM2Lean.Tests.IR.Sem.NorecurseThreads`): the refused ones
  (`twoThreads`, `inferred`, `inlined`) keep none of the globals they refuse a read of; `counter`,
  which an update already spares, keeps its own, and `updater`, whose update sits behind a branch,
  keeps none.

`threadLibNames` lists the thread library's `pthread_*` functions that take a pointer
(`ThreadFn`).
-/

namespace LLVM2Lean.Tests.IR.Syntax.LocKept
open LLVM2Lean.IR LLVM2Lean.Frontend

/-- The names of the kept globals of the module `src` elaborates to, or its error. -/
def keptNames (src : String) : List String :=
  match elaborateText src with
  | .ok m => m.keptGlobals.filterMap fun g => m.globals[g]?.map (·.name)
  | .error e => [s!"error: {e}"]

/-! ## Volatile accesses -/

/-- A volatile store to `@g`, a volatile load through a `getelementptr` of `@a`, plain accesses to
`@p`. -/
def volatileSrc : String := "
@g = internal global i32 0
@a = internal global [2 x i32] zeroinitializer
@p = internal global i32 0
define i32 @main() {
  store volatile i32 1, ptr @g, align 4
  %q = getelementptr inbounds [2 x i32], ptr @a, i64 0, i64 1
  %v = load volatile i32, ptr %q, align 4
  store i32 %v, ptr @p, align 4
  %w = load i32, ptr @p, align 4
  ret i32 %w
}
"

#guard keptNames volatileSrc == ["g", "a"]

/-- A `select` of `@g` and `@h` and a phi of `@z` and a `getelementptr` of `@k`, each accessed
volatile. The phi's access follows a conditional branch, so only the `select`'s is anchored. -/
def derivedSrc : String := "
@g = internal global i32 0
@h = internal global i32 0
@k = internal global i32 0
@z = internal global i32 0
define i32 @main(i32 %n) {
entry:
  %c = icmp eq i32 %n, 0
  %s = select i1 %c, ptr @g, ptr @h
  %v = load volatile i32, ptr %s, align 4
  br i1 %c, label %a, label %j
a:
  %q = getelementptr i8, ptr @k, i64 0
  br label %j
j:
  %p = phi ptr [ @z, %entry ], [ %q, %a ]
  store volatile i32 %v, ptr %p, align 4
  ret i32 0
}
"

#guard keptNames derivedSrc == ["g", "h"]

/-- A volatile `llvm.memcpy` from `@s` to `@d`, a plain one from `@s2` to `@d2`. -/
def memcpySrc : String := "
@s = internal global i32 0
@d = internal global i32 0
@s2 = internal global i32 0
@d2 = internal global i32 0
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  call void @llvm.memcpy.p0.p0.i64(ptr @d, ptr @s, i64 4, i1 true)
  call void @llvm.memcpy.p0.p0.i64(ptr @d2, ptr @s2, i64 4, i1 false)
  ret i32 0
}
"

#guard keptNames memcpySrc == ["s", "d"]

/-! ## Updates -/

/-- An `atomicrmw` on `@c`, a `cmpxchg` on `@x`, atomic loads and stores of `@y`. -/
def updateSrc : String := "
@c = internal global i32 0
@x = internal global i64 0
@y = internal global i32 0
define i32 @main() {
  %o = atomicrmw add ptr @c, i32 1 seq_cst, align 4
  %r = cmpxchg ptr @x, i64 0, i64 1 seq_cst seq_cst, align 8
  store atomic i32 1, ptr @y seq_cst, align 4
  %v = load atomic i32, ptr @y seq_cst, align 4
  ret i32 %v
}
"

#guard keptNames updateSrc == ["c", "x"]

/-! ## The thread library -/

/-- `@m` passed to `pthread_mutex_lock` and `pthread_mutex_unlock`, `@tid` and `@arg` to
`pthread_create`; `@e` to a declared function outside the thread library. -/
def threadSrc : String := "
@m = internal global [40 x i8] zeroinitializer, align 8
@arg = internal global i32 0
@tid = internal global i64 0
@e = internal global i32 0
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare void @ext(ptr)
define internal ptr @start(ptr %x) {
  ret ptr null
}
define i32 @main() {
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %b = call i32 @pthread_create(ptr @tid, ptr null, ptr @start, ptr @arg)
  %c = call i32 @pthread_mutex_unlock(ptr @m)
  call void @ext(ptr @e)
  ret i32 0
}
"

#guard keptNames threadSrc == ["m", "arg", "tid"]

-- `c109a`: `@G1` accessed by two helpers, `@G2`'s address an argument of the defined `@store_to`
-- and `@load_from`; `@arrive`'s update follows a call of a helper, so nothing is kept.
#guard keptNames Sem.NorecurseThreads.inlined == []

-- Each name of `threadLibNames` is a thread-library function's, and the list holds every
-- `pthread_*` one that takes a pointer.
#guard threadLibNames.all fun s => (ThreadFn.ofName? s).isSome
#guard ThreadFn.all.all fun f => threadLibNames.contains f.name ==
  (f.name.startsWith "pthread_" && f.ty.params.any (· matches .ptr ..))

/-! ## Stores of the address -/

/-- `@g`'s address stored, volatile, to `@slot`, then accessed volatile through the loaded
pointer: only `@slot` is kept. -/
def storeSrc : String := "
@g = internal global i32 0
@slot = internal global ptr null
define i32 @main() {
  store volatile ptr @g, ptr @slot, align 8
  %h = load ptr, ptr @slot, align 8
  store volatile i32 1, ptr %h, align 4
  ret i32 0
}
"

#guard keptNames storeSrc == ["slot"]

/-! ## Uses the module does not reach -/

/-- A volatile store to `@d` in a function nothing calls, to `@e` in a callback whose address is
passed out. -/
def liveSrc : String := "
@d = internal global i32 0
@e = internal global i32 0
declare void @reg(ptr)
define internal void @dead() {
  store volatile i32 1, ptr @d, align 4
  ret void
}
define internal void @cb() {
  store volatile i32 1, ptr @e, align 4
  ret void
}
define i32 @main() {
  call void @reg(ptr @cb)
  ret i32 0
}
"

#guard keptNames liveSrc == ["e"]

/-- A hand-built module: a volatile store to global 0 in block 1, which the entry jumps to when
`jump`. -/
def blockM (jump : Bool) : Module where
  globals := #[{ name := "g", ty := .int 32, isConst := false, init := some (.zero (.int 32)) }]
  funcs := #[{
    name := "main", ty := ⟨[], .void, false⟩
    blocks := #[
      { idom := none, inherit := 0, params := [], insts := [],
        term := if jump then .br ⟨1, []⟩ else .ret none },
      { idom := some 0, inherit := 0, params := [],
        insts := [.store (.int 32) (.const (.int 32 1)) (.const (.global 0)) 4 true],
        term := .ret none }] }]

#guard (blockM true).keptGlobals == [0]
#guard (blockM false).keptGlobals == []
#guard (blockM true).keptMask == [true] && (blockM false).keptMask == [false]
#guard (blockM true).locKept 0 && !(blockM false).locKept 0

/-! ## Anchored uses -/

/-- Uses on and off the anchored prefixes. `@main` passes `@routine` to `pthread_create` and calls
`@callee`, where its prefix ends; `@callee` updates `@c`, calls `@divider`, where its prefix ends,
and then stores to `@b`; `@divider` divides before it stores to `@k`; `@routine` updates `@d` and
calls `@guarded`, which stores to `@a` behind a branch; `@late`, which updates `@e`, is passed to
`pthread_create` after `@main`'s prefix ends. -/
def anchoredSrc : String := "
@a = internal global i32 0
@b = internal global i32 0
@c = internal global i32 0
@d = internal global i32 0
@e = internal global i32 0
@k = internal global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define internal void @guarded(i1 %f) {
entry:
  br i1 %f, label %use, label %done
use:
  store volatile i32 1, ptr @a, align 4
  br label %done
done:
  ret void
}
define internal i32 @divider(i32 %n) {
  %q = udiv i32 1, %n
  store volatile i32 1, ptr @k, align 4
  ret i32 %q
}
define internal i32 @callee(i32 %n) {
  %u = atomicrmw add ptr @c, i32 1 seq_cst
  %q = call i32 @divider(i32 %n)
  store volatile i32 1, ptr @b, align 4
  ret i32 %q
}
define internal ptr @routine(ptr %x) {
  %u = atomicrmw add ptr @d, i32 1 seq_cst
  call void @guarded(i1 false)
  ret ptr null
}
define internal ptr @late(ptr %x) {
  %u = atomicrmw add ptr @e, i32 1 seq_cst
  ret ptr null
}
define i32 @main(i32 %n) {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @routine, ptr null)
  %r = call i32 @callee(i32 %n)
  %c2 = call i32 @pthread_create(ptr %t, ptr null, ptr @late, ptr null)
  ret i32 %r
}
"

#guard keptNames anchoredSrc == ["c", "d"]

-- With no `main`, no function is anchored and nothing is kept.
#guard keptNames (volatileSrc.replace "@main" "@entry") == []

/-- `c112a`: `@f`'s uses of `@G` of every kind sit behind a branch on a flag that both calls pass
as false; IPSCCP deletes them and `-O2` localizes `@G`. -/
def c112a : String :=
  include_str "../../../../corpus/llvm-readings/c112a-kept-use-ipsccp-threads.ll"

/-- `c112b`: `@f`'s volatile store follows a call of `@stop`, which never returns, behind a branch
on an external global. -/
def c112b : String :=
  include_str "../../../../corpus/llvm-readings/c112b-kept-use-noreturn-threads.ll"

/-- `c112c`: `@toucher` updates `@G`, and `@main` passes it to `pthread_create` behind a branch on
a local it stored 0 to. -/
def c112c : String :=
  include_str "../../../../corpus/llvm-readings/c112c-kept-use-dead-routine-threads.ll"

-- None keeps `@G`; `c112c`'s `@arrive`, updated in `@f`'s anchored prefix, is kept.
#guard keptNames c112a == [] && keptNames c112b == []
#guard keptNames c112c == ["arrive"]

/-! ## Corpus cases -/

/-- `condvar_bb` at `-O2` (`bench/cases/f7`): two threads hand over a bounded buffer under `@m`,
waiting on `@notempty` and `@notfull`. -/
def condvarBb : String := include_str "../../../../bench/cases/f7/ll/condvar_bb.O2.ll"

#guard keptNames condvarBb == []

-- The localization refusal's cases: the refused ones (`c76`, `c77`) keep only `@arrive`, never
-- `@G`; `counter`'s update of `@G` in `@f`'s entry keeps it, `updater`'s, behind a branch, does not.
#guard keptNames Sem.NorecurseThreads.twoThreads == ["arrive"]
#guard keptNames Sem.NorecurseThreads.inferred == ["arrive"]
#guard keptNames Sem.NorecurseThreads.counter == ["G", "arrive"]
#guard keptNames Sem.NorecurseThreads.updater == []

end LLVM2Lean.Tests.IR.Syntax.LocKept
