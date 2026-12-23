; ModuleID = 'src/vla_alloca.c'
source_filename = "src/vla_alloca.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @tri(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp.not35 = icmp slt i32 %n, 1
  br i1 %cmp.not35, label %for.cond.cleanup, label %for.body.preheader

for.body.preheader:                               ; preds = %entry
  %0 = add nuw i32 %n, 1
  %wide.trip.count47 = zext i32 %0 to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.cond.cleanup10, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add14, %for.cond.cleanup10 ]
  ret i32 %s.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.cond.cleanup10
  %indvars.iv44 = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next45, %for.cond.cleanup10 ]
  %s.037 = phi i32 [ 0, %for.body.preheader ], [ %add14, %for.cond.cleanup10 ]
  %mul = shl nuw nsw i64 %indvars.iv44, 2
  %1 = alloca i8, i64 %mul, align 16
  br label %for.body5

for.body5:                                        ; preds = %for.body, %for.body5
  %indvars.iv = phi i64 [ 0, %for.body ], [ %indvars.iv.next, %for.body5 ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %indvars.iv
  %2 = trunc nuw nsw i64 %indvars.iv.next to i32
  store i32 %2, ptr %arrayidx, align 4, !tbaa !9
  %exitcond.not = icmp eq i64 %indvars.iv.next, %indvars.iv44
  br i1 %exitcond.not, label %for.body11, label %for.body5, !llvm.loop !10

for.cond.cleanup10:                               ; preds = %for.body11
  %indvars.iv.next45 = add nuw nsw i64 %indvars.iv44, 1
  %exitcond48.not = icmp eq i64 %indvars.iv.next45, %wide.trip.count47
  br i1 %exitcond48.not, label %for.cond.cleanup, label %for.body, !llvm.loop !13

for.body11:                                       ; preds = %for.body5, %for.body11
  %indvars.iv39 = phi i64 [ %indvars.iv.next40, %for.body11 ], [ 0, %for.body5 ]
  %s.133 = phi i32 [ %add14, %for.body11 ], [ %s.037, %for.body5 ]
  %arrayidx13 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %indvars.iv39
  %3 = load i32, ptr %arrayidx13, align 4, !tbaa !9
  %add14 = add nsw i32 %3, %s.133
  %indvars.iv.next40 = add nuw nsw i64 %indvars.iv39, 1
  %exitcond43.not = icmp eq i64 %indvars.iv.next40, %indvars.iv44
  br i1 %exitcond43.not, label %for.cond.cleanup10, label %for.body11, !llvm.loop !14
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @tri(i32 noundef 6)
  ret i32 %call
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !11, !12}
!14 = distinct !{!14, !11, !12}
