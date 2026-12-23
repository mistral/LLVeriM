; A racing C string read: main takes strlen(@s) while the thread it created stores into @s. The
; read races, but its extent depends on the bytes it reads, so the poisoning heap cannot poison
; it: under the race rule the run is unsupported, not a fixpoint.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@s = global [4 x i8] zeroinitializer, align 1

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %n = call i64 @strlen(ptr @s)
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  %r = trunc i64 %n to i32
  ret i32 %r
}

define ptr @w(ptr %p) {
entry:
  store i8 65, ptr @s, align 1
  ret ptr null
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare i64 @strlen(ptr)
