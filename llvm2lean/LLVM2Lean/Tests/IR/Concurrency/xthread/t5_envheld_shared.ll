; T5: the environment is one for every thread (docs: calls, "Pointers the environment holds";
; threads and GPU launches, "What cross-thread checks miss"). The worker is spawned first, so
; without the registry its copy of the pointers the environment holds (`St.envHeld`, copied at the
; spawn) misses what main gives it later; the registry holds one set for every thread.
; `f(ptr captures(none) %p)` hands %p to the external @keep, which may keep it; f returns, which
; revokes the pointer's root; main then releases @go; the worker waits for it and calls the external
; @touch, which may write memory. The environment, judged as legal LLVM code, does not access
; through the kept pointer after f returned (LangRef c46feed:3909-3917, 3922-3932): defined, as it is
; when main itself makes the call (until 0.3.0: `unsupported`, `envApproxWhy?`). config: default
; without the registry: exit 0    (the worker's copy of envHeld does not hold the kept pointer)
; over the registry:    exit 0   (every schedule)
@g = global i32 0
@go = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @keep(ptr)
declare void @touch()

define void @f(ptr captures(none) %p) {
  call void @keep(ptr %p)
  ret void
}

define ptr @worker(ptr %arg) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @go acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %run
run:
  call void @touch()
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr @g)
  store atomic i32 1, ptr @go release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}
