; ModuleID = 'sgdk-pr-295-rounded-int__buggy.ll'
source_filename = "src/maths.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: alwaysinline nounwind uwtable
define dso_local signext i16 @fix16ToRoundedInt(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = mul nsw i32 %2, 64
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = ashr i32 %8, 6
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = add nsw i32 %11, 1
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = ashr i32 %15, 6
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 7, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 1}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = !{!"Ubuntu clang version 14.0.0-1ubuntu1.1"}
