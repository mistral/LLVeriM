; ModuleID = 'zstd-pr-3362__fixed.ll'
source_filename = "lib/compress/zstd_compress.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @ZSTD_compressBound(i64 noundef %0) #0 {
  %2 = icmp ugt i64 %0, -71777214294589696
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  br label %15

4:                                                ; preds = %1
  %5 = lshr i64 %0, 8
  %6 = add i64 %0, %5
  %7 = icmp ult i64 %0, 131072
  br i1 %7, label %8, label %11

8:                                                ; preds = %4
  %9 = sub i64 131072, %0
  %10 = lshr i64 %9, 11
  br label %12

11:                                               ; preds = %4
  br label %12

12:                                               ; preds = %11, %8
  %13 = phi i64 [ %10, %8 ], [ 0, %11 ]
  %14 = add i64 %6, %13
  br label %15

15:                                               ; preds = %12, %3
  %16 = phi i64 [ 0, %3 ], [ %14, %12 ]
  %17 = icmp eq i64 %16, 0
  br i1 %17, label %18, label %19

18:                                               ; preds = %15
  br label %20

19:                                               ; preds = %15
  br label %20

20:                                               ; preds = %19, %18
  %.0 = phi i64 [ -72, %18 ], [ %16, %19 ]
  ret i64 %.0
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 7, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 1}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = !{!"Ubuntu clang version 14.0.0-1ubuntu1.1"}
