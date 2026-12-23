; ModuleID = 'll/union_pun.O0raw.ll'
source_filename = "src/union_pun.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.U = type { float }
%union.anon = type { double }

@.str = private unnamed_addr constant [10 x i8] c"%x %u %u\0A\00", align 1
@.str.1 = private unnamed_addr constant [4 x i8] c"%f\0A\00", align 1
@.str.2 = private unnamed_addr constant [6 x i8] c"%llx\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca %union.U, align 4
  %y = alloca %union.anon, align 8
  store float 1.000000e+00, ptr %x, align 4
  %0 = load i32, ptr %x, align 4
  %arrayidx = getelementptr inbounds [4 x i8], ptr %x, i64 0, i64 0
  %1 = load i8, ptr %arrayidx, align 4
  %conv = zext i8 %1 to i32
  %arrayidx1 = getelementptr inbounds [4 x i8], ptr %x, i64 0, i64 3
  %2 = load i8, ptr %arrayidx1, align 1
  %conv2 = zext i8 %2 to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %conv, i32 noundef %conv2)
  store i32 1078530011, ptr %x, align 4
  %3 = load float, ptr %x, align 4
  %conv3 = fpext float %3 to double
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, double noundef %conv3)
  store double -0.000000e+00, ptr %y, align 8
  %4 = load i64, ptr %y, align 8
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i64 noundef %4)
  %arrayidx6 = getelementptr inbounds [4 x i8], ptr %x, i64 0, i64 3
  %5 = load i8, ptr %arrayidx6, align 1
  %conv7 = zext i8 %5 to i32
  %6 = load i64, ptr %y, align 8
  %shr = lshr i64 %6, 60
  %conv8 = trunc i64 %shr to i32
  %add = add nsw i32 %conv7, %conv8
  %and = and i32 %add, 127
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
