; A racing read whose value is never used: `main` loads @x while the thread it created stores to
; it, unordered by happens-before, and drops the value. Under the race rule the load reads
; poison, which nothing uses, so the run is defined: it returns 0 and prints "done".
; Written by hand (the C equivalent's unused load would not survive -O2).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local global i32 0, align 4
@.str = private unnamed_addr constant [6 x i8] c"done\0A\00", align 1

define dso_local i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @w, ptr noundef null)
  %unused = load i32, ptr @x, align 4
  %0 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str)
  ret i32 0
}

define internal ptr @w(ptr noundef %p) {
entry:
  store i32 1, ptr @x, align 4
  ret ptr null
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef)

declare i32 @pthread_join(i64 noundef, ptr noundef)

declare i32 @printf(ptr noundef, ...)
