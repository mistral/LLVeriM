; As `c77`, `@f` taking a flag that both calls pass as false, under which `@f` has a use of `@G`
; of each kind `Module.locKept` counts: a volatile store and load, an `atomicrmw`, a `cmpxchg` and
; the address passed to `pthread_mutex_unlock`. The block is reachable from `@f`'s entry and `@f`
; from `@main`, but IPSCCP folds the flag and deletes the block
; (`c112a-kept-use-ipsccp-threads.ipsccp.ll`); FunctionAttrs then infers `norecurse` and the
; GlobalOpt after the inliner localizes `@G` (`c112a-kept-use-ipsccp-threads.O2.ll`): `-O2`
; changes the exit code from 1 to 2.
; PASSES: ipsccp
; CLANG: yes
; LangRef c46feed:2520-2530 (`norecurse`), as `c76`. Ours: `unsupported`, as `c76`: no use is
; anchored (R09); the static test of 0.4.0's first draft kept `@G`: defined, exit 1.
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i32 @pthread_mutex_unlock(ptr)
define internal i32 @f(i32 %id, i1 %flag) noinline {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  br i1 %flag, label %uses, label %arrive
uses:
  store volatile i32 7, ptr @G, align 4
  %vl = load volatile i32, ptr @G, align 4
  %u = atomicrmw add ptr @G, i32 1 seq_cst
  %x = cmpxchg ptr @G, i32 0, i32 1 seq_cst seq_cst
  %m = call i32 @pthread_mutex_unlock(ptr @G)
  br label %arrive
arrive:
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
  %r = call i32 @f(i32 2, i1 false)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1, i1 false)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}
