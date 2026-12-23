; Two atomic accesses of different extents: main loads the low i16 of @g atomically while the
; thread it created stores the whole i32 atomically. They do not access the exact same bytes, so
; they race (LangRef c46feed:4138-4146) although both are atomic: under the race rule the load
; reads poison, and the branch on it is UB. With an i32 load in its place, the same bytes, they
; do not race.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0, align 4

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %v = load atomic i16, ptr @g seq_cst, align 2
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  %c = icmp eq i16 %v, 7
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

define ptr @w(ptr %p) {
entry:
  store atomic i32 65537, ptr @g seq_cst, align 4
  ret ptr null
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
