; Message passing through a flag of another extent: the thread main creates stores @x, then
; stores 1 to the i32 flag @f with `release`; main loads the flag's low byte with `acquire` and,
; if it reads 1, loads @x. The i8 load does not access the exact same bytes as the i32 store, so
; it does not synchronise with it even when it reads it (LangRef c46feed:4260-4266: only a
; perfectly overlapping acquire does): the flag's accesses race (c46feed:4138-4146), and so do
; @x's. Under the race rule the flag's load reads poison, and the branch on it is UB, under every
; schedule. With an i32 acquire load there is no race.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = global i32 0, align 4
@f = global i32 0, align 4

define ptr @t(ptr %a) {
entry:
  store i32 1, ptr @x, align 4
  store atomic i32 1, ptr @f release, align 4
  ret ptr null
}

define i32 @main() {
entry:
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %v = load atomic i8, ptr @f acquire, align 1
  %c = icmp eq i8 %v, 1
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
