; An unordered atomic load in a module that creates threads: LangRef gives unordered accesses no
; coherence (c46feed:4247-4248), the models give every atomic access monotonic's, so the logging
; and poisoning heaps answer unsupported rather than judge it.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0, align 4

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %v = load atomic i32, ptr @g unordered, align 4
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 %v
}

define ptr @w(ptr %p) {
entry:
  store atomic i32 65537, ptr @g seq_cst, align 4
  ret ptr null
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
