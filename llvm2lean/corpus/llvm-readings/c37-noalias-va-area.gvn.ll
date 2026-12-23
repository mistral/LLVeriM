; ModuleID = 'c37-noalias-va-area.ll'
source_filename = "c37-noalias-va-area.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@gp = global ptr null

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #0

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #0

; Function Attrs: noinline
define noalias ptr @f() #1 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: noinline
define i32 @g(i32 %n, ...) #1 {
  %ap = alloca [24 x i8], align 8
  call void @llvm.va_start.p0(ptr %ap)
  %sp = getelementptr i8, ptr %ap, i64 16
  %q = load ptr, ptr %sp, align 8
  store ptr %q, ptr @gp, align 8
  %p = call ptr @f()
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 1
}

define i32 @main() {
  %r = call i32 (i32, ...) @g(i32 0, i32 5)
  ret i32 %r
}

attributes #0 = { nocallback nofree nosync nounwind willreturn }
attributes #1 = { noinline }
