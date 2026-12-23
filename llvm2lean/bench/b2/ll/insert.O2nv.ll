; ModuleID = 'insert.c'
source_filename = "insert.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @insert(ptr nofree noundef captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %idxprom = sext i32 %n to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %cmp22 = icmp sgt i32 %n, 0
  br i1 %cmp22, label %land.rhs, label %while.end

land.rhs:                                         ; preds = %entry, %while.body
  %j.023 = phi i32 [ %dec, %while.body ], [ %n, %entry ]
  %1 = zext nneg i32 %j.023 to i64
  %2 = getelementptr [4 x i8], ptr %a, i64 %1
  %arrayidx2 = getelementptr i8, ptr %2, i64 -4
  %3 = load i32, ptr %arrayidx2, align 4, !tbaa !9
  %cmp3 = icmp sgt i32 %3, %0
  br i1 %cmp3, label %while.body, label %while.end.loopexit

while.body:                                       ; preds = %land.rhs
  store i32 %3, ptr %2, align 4, !tbaa !9
  %dec = add nsw i32 %j.023, -1
  %cmp = icmp sgt i32 %j.023, 1
  br i1 %cmp, label %land.rhs, label %while.end.loopexit, !llvm.loop !10

while.end.loopexit:                               ; preds = %while.body, %land.rhs
  %j.0.lcssa.ph = phi i32 [ %j.023, %land.rhs ], [ 0, %while.body ]
  %.pre = zext nneg i32 %j.0.lcssa.ph to i64
  br label %while.end

while.end:                                        ; preds = %while.end.loopexit, %entry
  %idxprom9.pre-phi = phi i64 [ %.pre, %while.end.loopexit ], [ %idxprom, %entry ]
  %arrayidx10 = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom9.pre-phi
  store i32 %0, ptr %arrayidx10, align 4, !tbaa !9
  ret void
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"Homebrew clang version 23.1.3"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
