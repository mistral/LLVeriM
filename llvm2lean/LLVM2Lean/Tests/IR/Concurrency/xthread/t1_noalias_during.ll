; T1: another thread's access during a `noalias` call (LangRef c46feed:1523-1527).
; `f(ptr noalias %p)` stores through %p, releases @start and waits for @done. The worker waits for
; @start, stores to @g through @g (not based on %p) and releases @done: its store happens after
; f's entry and before f's exit, to a byte f modified through %p.
; config: noaliasExact
; without the registry: exit 2    (the worker's store is judged against the worker's activations only)
; over the registry:    ub in 1   (every schedule)
@g = global i32 0
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define void @f(ptr noalias %p) {
entry:
  store i32 1, ptr %p, align 4
  store atomic i32 1, ptr @start release, align 4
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
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  store i32 2, ptr @g, align 4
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
}
