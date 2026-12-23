; ModuleID = 'snappy-pr-242__fixed.ll'
source_filename = "snappy.cc"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Normalized verification fixture: Clang emitted `#2 = { nounwind }` on both
; calls below. The call-site group was left out when this IR was prepared; it is
; redundant with the in-module callee's `#0 = { ... nounwind ... }` contract, and
; the probe `drivers/snappy-pr-242.callsite-nounwind.ll` shows the semantics accepts one.

$size_t_max = comdat any

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i64 @_ZN6snappy19MaxCompressedLengthEm(i64 noundef %0) #0 {
  %2 = call noundef i64 @size_t_max()
  %3 = sub i64 %2, 32
  %4 = udiv i64 %3, 7
  %5 = mul i64 %4, 6
  %6 = icmp ugt i64 %0, %5
  br i1 %6, label %7, label %9

7:                                                ; preds = %1
  %8 = call noundef i64 @size_t_max()
  br label %13

9:                                                ; preds = %1
  %10 = add i64 32, %0
  %11 = udiv i64 %0, 6
  %12 = add i64 %10, %11
  br label %13

13:                                               ; preds = %9, %7
  %.0 = phi i64 [ %8, %7 ], [ %12, %9 ]
  ret i64 %.0
}

; Function Attrs: mustprogress noinline nounwind uwtable
define weak_odr dso_local noundef i64 @size_t_max() #0 comdat align 2 {
  ret i64 -1
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nosync nounwind readnone speculatable willreturn }
!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.ident = !{!7}

!0 = !{i32 7, !"Dwarf Version", i32 5}
!1 = !{i32 2, !"Debug Info Version", i32 3}
!2 = !{i32 1, !"wchar_size", i32 4}
!3 = !{i32 7, !"PIC Level", i32 2}
!4 = !{i32 7, !"PIE Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 2}
!7 = !{!"Ubuntu clang version 14.0.0-1ubuntu1.1"}
