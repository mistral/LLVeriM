; ModuleID = 'll/iriw_sc.O0nflraw.ll'
source_filename = "src/iriw_sc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local global i32 0, align 4
@y = dso_local global i32 0, align 4
@r0 = dso_local global i32 0, align 4
@r1 = dso_local global i32 0, align 4
@r2 = dso_local global i32 0, align 4
@r3 = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @w0(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @x seq_cst, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @w1(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @y seq_cst, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @rd0(ptr noundef %a) #0 {
entry:
  %0 = load atomic i32, ptr @x seq_cst, align 4
  store i32 %0, ptr @r0, align 4
  %1 = load atomic i32, ptr @y seq_cst, align 4
  store i32 %1, ptr @r1, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @rd1(ptr noundef %a) #0 {
entry:
  %0 = load atomic i32, ptr @y seq_cst, align 4
  store i32 %0, ptr @r2, align 4
  %1 = load atomic i32, ptr @x seq_cst, align 4
  store i32 %1, ptr @r3, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %c = alloca i64, align 8
  %d = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @w0, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @w1, ptr noundef null)
  %call2 = call i32 @pthread_create(ptr noundef %c, ptr noundef null, ptr noundef @rd0, ptr noundef null)
  %call3 = call i32 @pthread_create(ptr noundef %d, ptr noundef null, ptr noundef @rd1, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call4 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call5 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i64, ptr %c, align 8
  %call6 = call i32 @pthread_join(i64 noundef %2, ptr noundef null)
  %3 = load i64, ptr %d, align 8
  %call7 = call i32 @pthread_join(i64 noundef %3, ptr noundef null)
  %4 = load i32, ptr @r0, align 4
  %5 = load i32, ptr @r1, align 4
  %mul = mul nsw i32 2, %5
  %add = add nsw i32 %4, %mul
  %6 = load i32, ptr @r2, align 4
  %mul8 = mul nsw i32 4, %6
  %add9 = add nsw i32 %add, %mul8
  %7 = load i32, ptr @r3, align 4
  %mul10 = mul nsw i32 8, %7
  %add11 = add nsw i32 %add9, %mul10
  ret i32 %add11
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
