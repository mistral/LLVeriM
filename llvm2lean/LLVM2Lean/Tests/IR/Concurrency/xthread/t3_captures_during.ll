; T3: another thread's access through a `captures(none)` argument while the call is live
; (LangRef c46feed:3908-3918: only accesses "performed after the function returns (or unwinds)"
; are UB; capturing itself is not). `f(ptr captures(none) %p)` stores %p to @slot, releases
; @start and waits for @done; the worker waits for @start, stores 3 through the loaded pointer and
; releases @done.
; config: default
; without the registry: ub in 1   (the worker has no live activation f, so the root reads as revoked: a false UB)
; over the registry:    exit 3    (every schedule)
@g = global i32 0
@slot = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define void @f(ptr captures(none) %p) {
entry:
  store ptr %p, ptr @slot, align 8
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
  %q = load ptr, ptr @slot, align 8
  store i32 3, ptr %q, align 4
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
