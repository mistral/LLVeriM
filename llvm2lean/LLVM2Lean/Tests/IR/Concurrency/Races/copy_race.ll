; A racing copy: main copies @g to @h with llvm.memcpy while the thread it created stores to @g,
; joins, then branches on @h. The copy's read races, so under the race rule it reads poison, the
; copied bytes are poison and the branch is UB, as with a load and a store in its place.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0, align 4
@h = global i32 0, align 4

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 @h, ptr align 4 @g, i64 4, i1 false)
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  %v = load i32, ptr @h, align 4
  %c = icmp eq i32 %v, 7
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

define ptr @w(ptr %p) {
entry:
  store i32 1, ptr @g, align 4
  ret ptr null
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
