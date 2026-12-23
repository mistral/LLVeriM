; A defined function's `noalias` result that points into another thread's `alloca`, published in a
; global, which the caller reaches through a load before the call.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @worker(ptr %arg) {
entry:
  %a = alloca i32
  store i32 0, ptr %a
  store atomic ptr %a, ptr @gp release, align 8
  br label %wait
wait:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %wait, label %out
out:
  ret ptr null
}
define noalias ptr @f() noinline {
  %r = load atomic ptr, ptr @gp acquire, align 8
  ret ptr %r
}
define i32 @main() {
entry:
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin
spin:
  %q = load atomic ptr, ptr @gp acquire, align 8
  %n = icmp eq ptr %q, null
  br i1 %n, label %spin, label %go
go:
  %p = call ptr @f()
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  store atomic i32 1, ptr @done release, align 4
  %tid = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 %v
}
