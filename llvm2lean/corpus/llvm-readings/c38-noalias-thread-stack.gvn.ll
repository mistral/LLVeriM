; ModuleID = 'c38-noalias-thread-stack.ll'
source_filename = "c38-noalias-thread-stack.ll"

@gp = global ptr null
@done = global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr)

declare i32 @pthread_join(i64, ptr)

define ptr @worker(ptr %arg) {
entry:
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  store atomic ptr %a, ptr @gp release, align 8
  br label %wait

wait:                                             ; preds = %wait, %entry
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %wait, label %out

out:                                              ; preds = %wait
  ret ptr null
}

; Function Attrs: noinline
define noalias ptr @f() #0 {
  %r = load atomic ptr, ptr @gp acquire, align 8
  ret ptr %r
}

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  br label %spin

spin:                                             ; preds = %spin, %entry
  %q = load atomic ptr, ptr @gp acquire, align 8
  %n = icmp eq ptr %q, null
  br i1 %n, label %spin, label %go

go:                                               ; preds = %spin
  %p = call ptr @f()
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  store atomic i32 1, ptr @done release, align 4
  %tid = load i64, ptr %t, align 4
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 1
}

attributes #0 = { noinline }
