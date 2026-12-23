; A release sequence through an update of another extent: the thread main creates stores @x,
; stores 1 to the i32 flag @f with `release`, then updates the flag's low half (an i16
; `atomicrmw add 0`, monotonic); main loads the low half with `acquire` (the same bytes as the
; update) and, if it reads 1, loads @x. The update does not access the exact same bytes as the
; release store, so it does not continue its release sequence (LangRef c46feed:4260-4266: only
; perfectly overlapping read-modify-writes do), and main's load, which reads the monotonic update,
; synchronises with nothing: @x's accesses race, and so do the i16 load and the i32 store. Under
; the race rule the flag's load reads poison and the branch on it is UB. With an i32 update and an
; i32 load the release sequence holds and there is no race.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = global i32 0, align 4
@f = global i32 0, align 4

define ptr @t(ptr %a) {
entry:
  store i32 1, ptr @x, align 4
  store atomic i32 1, ptr @f release, align 4
  %u = atomicrmw add ptr @f, i16 0 monotonic, align 2
  ret ptr null
}

define i32 @main() {
entry:
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %v = load atomic i16, ptr @f acquire, align 2
  %c = icmp eq i16 %v, 1
  br i1 %c, label %rd, label %end
rd:
  %y = load i32, ptr @x, align 4
  br label %end
end:
  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
