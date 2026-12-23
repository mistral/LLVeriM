; T4: another thread frees the object of a `nofreeobj` argument during the call (LangRef
; c46feed:1594-1608: "any free of the underlying object must happen-before function entry or
; function exit must happen-before the free"). main allocates the object and publishes it in @obj
; before the spawn; `f(ptr nofreeobj %p)` releases @start and waits for @done; the worker waits for
; @start, frees the object through the pointer it loads from @obj (not based on %p) and releases
; @done.
; config: default
; without the registry: exit 0    (the worker's free is checked against the worker's activations only)
; over the registry:    ub in 1   (every schedule)
@obj = global ptr null
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)

define void @f(ptr nofreeobj %p) {
entry:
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
  %q = load ptr, ptr @obj, align 8
  call void @free(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}
