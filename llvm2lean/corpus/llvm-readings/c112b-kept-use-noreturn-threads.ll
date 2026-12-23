; As `c77`, `@f` having a volatile store to `@G` after a call of `@stop`, which never returns,
; under a test of `@ext`, which no pass knows (it is 0 when the program runs). The store is
; reachable from `@f`'s entry, so `@G` is kept; FunctionAttrs infers `noreturn` for `@stop`,
; SimplifyCFG deletes what follows the call, and the GlobalOpt after the inliner localizes `@G`
; (`c112b-kept-use-noreturn-threads.O2.ll`): `-O2` changes the exit code from 1 to 2.
; CLANG: yes
; LangRef c46feed:2520-2530 (`norecurse`), as `c76`. Ours: `unsupported`, as `c76`: the store is
; not anchored (R09); the static test of 0.4.0's first draft kept `@G`: defined, exit 1.
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
@ext = global i32 0
define internal void @stop() noinline {
entry:
  br label %loop
loop:
  br label %loop
}
define internal i32 @f(i32 %id) noinline {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  %e = load i32, ptr @ext, align 4
  %c = icmp ne i32 %e, 0
  br i1 %c, label %stuck, label %arrive
stuck:
  call void @stop()
  store volatile i32 7, ptr @G, align 4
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
}
