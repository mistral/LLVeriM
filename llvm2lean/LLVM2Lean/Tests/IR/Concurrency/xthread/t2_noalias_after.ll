; T2: another thread's access after a `noalias` call returned (LangRef c46feed:1523-1527: "function
; exit happens-before them"). `f(ptr noalias %p)` stores through %p and returns; main then releases
; @start; the worker waits for it and stores to @g through @g.
; config: noaliasExact
; without the registry: exit 2
; over the registry:    exit 2    (every schedule; the registry no longer holds f once it returned)
@g = global i32 0
@start = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define void @f(ptr noalias %p) {
  store i32 1, ptr %p, align 4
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
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr @g)
  store atomic i32 1, ptr @start release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @g
  ret i32 %v
}
