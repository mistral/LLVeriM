; T4b: the same free after the call returned ("function exit must happen-before the free"):
; defined. `f(ptr nofreeobj %p)` returns; main then releases @start; the worker waits for it and
; frees the object.
; config: default
; without the registry: exit 0
; over the registry:    exit 0    (every schedule)
@obj = global ptr null
@start = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)

define void @f(ptr nofreeobj %p) {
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
  ret ptr null
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @obj, align 8
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  call void @f(ptr %m)
  store atomic i32 1, ptr @start release, align 4
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret i32 0
}
