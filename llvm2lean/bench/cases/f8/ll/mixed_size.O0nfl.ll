; ModuleID = 'll/mixed_size.O0nflraw.ll'
source_filename = "src/mixed_size.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.U = type { i64 }

@u = dso_local global %union.U zeroinitializer, align 8
@r = dso_local global i32 0, align 4
@.str = private unnamed_addr constant [10 x i8] c"%x %x %x\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t0(ptr noundef %a) #0 {
entry:
  store atomic i64 1229782938533634594, ptr @u monotonic, align 8
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t1(ptr noundef %a) #0 {
entry:
  %0 = load atomic i32, ptr getelementptr inbounds nuw (i8, ptr @u, i64 4) monotonic, align 4
  store i32 %0, ptr @r, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  store atomic i64 72623859790382856, ptr @u seq_cst, align 8
  %0 = load atomic i32, ptr @u seq_cst, align 8
  %1 = load atomic i32, ptr getelementptr inbounds nuw (i8, ptr @u, i64 4) seq_cst, align 4
  %2 = load i8, ptr @u, align 8
  %conv = zext i8 %2 to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %1, i32 noundef %conv)
  %call2 = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @t0, ptr noundef null)
  %call3 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @t1, ptr noundef null)
  %3 = load i64, ptr %a, align 8
  %call4 = call i32 @pthread_join(i64 noundef %3, ptr noundef null)
  %4 = load i64, ptr %b, align 8
  %call5 = call i32 @pthread_join(i64 noundef %4, ptr noundef null)
  %5 = load i32, ptr @r, align 4
  %and = and i32 %5, 255
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #1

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
