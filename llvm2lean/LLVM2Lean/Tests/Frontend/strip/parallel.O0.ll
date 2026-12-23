; Clang 23.1.3 output with access groups (the strip contract, `LLVM2Lean/Frontend/Strip.lean`), from
;   int a[64], b[64];
;   int main(void) {
;   #pragma clang loop vectorize(assume_safety)
;     for (int i = 0; i < 64; i++) a[i] = b[i] + 1;
;     return a[3];
;   }
; by clang --target=x86_64-unknown-linux-gnu -O0 -Xclang -disable-O0-optnone -S -emit-llvm, then
; opt -passes=mem2reg. `main` returns 1.
; ModuleID = 'par.O0raw.ll'
source_filename = "par.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@b = dso_local global [64 x i32] zeroinitializer, align 16
@a = dso_local global [64 x i32] zeroinitializer, align 16

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
  br label %1

1:                                                ; preds = %10, %0
  %.0 = phi i32 [ 0, %0 ], [ %11, %10 ]
  %2 = icmp slt i32 %.0, 64
  br i1 %2, label %3, label %12

3:                                                ; preds = %1
  %4 = sext i32 %.0 to i64
  %5 = getelementptr inbounds [64 x i32], ptr @b, i64 0, i64 %4
  %6 = load i32, ptr %5, align 4, !llvm.access.group !5
  %7 = add nsw i32 %6, 1
  %8 = sext i32 %.0 to i64
  %9 = getelementptr inbounds [64 x i32], ptr @a, i64 0, i64 %8
  store i32 %7, ptr %9, align 4, !llvm.access.group !5
  br label %10

10:                                               ; preds = %3
  %11 = add nsw i32 %.0, 1
  br label %1, !llvm.loop !6

12:                                               ; preds = %1
  %13 = load i32, ptr getelementptr inbounds nuw (i8, ptr @a, i64 12), align 4
  ret i32 %13
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"Homebrew clang version 23.1.3"}
!5 = distinct !{}
!6 = distinct !{!6, !7, !8, !9}
!7 = !{!"llvm.loop.mustprogress"}
!8 = !{!"llvm.loop.parallel_accesses", !5}
!9 = !{!"llvm.loop.vectorize.enable", i1 true}
