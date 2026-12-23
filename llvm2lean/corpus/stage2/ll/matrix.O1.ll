; ModuleID = 'src/matrix.c'
source_filename = "src/matrix.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@A = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@B = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@C = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  br label %for.cond1.preheader

for.cond1.preheader:                              ; preds = %entry, %for.cond.cleanup3
  %indvars.iv103 = phi i64 [ 0, %entry ], [ %indvars.iv.next104, %for.cond.cleanup3 ]
  %0 = add nuw i64 %indvars.iv103, 4294967291
  %arrayidx = getelementptr inbounds nuw [32 x i8], ptr @A, i64 %indvars.iv103
  %arrayidx10 = getelementptr inbounds nuw [32 x i8], ptr @B, i64 %indvars.iv103
  br label %for.body4

for.cond.cleanup3:                                ; preds = %for.body4
  %indvars.iv.next104 = add nuw nsw i64 %indvars.iv103, 1
  %exitcond107.not = icmp eq i64 %indvars.iv.next104, 8
  br i1 %exitcond107.not, label %for.cond22.preheader, label %for.cond1.preheader, !llvm.loop !9

for.body4:                                        ; preds = %for.cond1.preheader, %for.body4
  %indvars.iv = phi i64 [ 0, %for.cond1.preheader ], [ %indvars.iv.next, %for.body4 ]
  %1 = shl nuw nsw i64 %indvars.iv, 1
  %2 = add i64 %0, %1
  %arrayidx6 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx, i64 %indvars.iv
  %3 = trunc i64 %2 to i32
  store i32 %3, ptr %arrayidx6, align 4, !tbaa !12
  %4 = mul nuw nsw i64 %indvars.iv, %indvars.iv103
  %5 = trunc nuw nsw i64 %4 to i32
  %rem = urem i32 %5, 7
  %sub8 = add nsw i32 %rem, -3
  %arrayidx12 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx10, i64 %indvars.iv
  store i32 %sub8, ptr %arrayidx12, align 4, !tbaa !12
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 8
  br i1 %exitcond.not, label %for.cond.cleanup3, label %for.body4, !llvm.loop !13

for.cond22.preheader:                             ; preds = %for.cond.cleanup3, %for.cond.cleanup24
  %indvars.iv116 = phi i64 [ %indvars.iv.next117, %for.cond.cleanup24 ], [ 0, %for.cond.cleanup3 ]
  %arrayidx31 = getelementptr inbounds nuw [32 x i8], ptr @A, i64 %indvars.iv116
  %arrayidx44 = getelementptr inbounds nuw [32 x i8], ptr @C, i64 %indvars.iv116
  br label %for.cond26.preheader

for.cond26.preheader:                             ; preds = %for.cond22.preheader, %for.cond.cleanup28
  %indvars.iv112 = phi i64 [ 0, %for.cond22.preheader ], [ %indvars.iv.next113, %for.cond.cleanup28 ]
  %invariant.gep = getelementptr inbounds nuw [4 x i8], ptr @B, i64 %indvars.iv112
  br label %for.body29

for.cond.cleanup24:                               ; preds = %for.cond.cleanup28
  %indvars.iv.next117 = add nuw nsw i64 %indvars.iv116, 1
  %exitcond119.not = icmp eq i64 %indvars.iv.next117, 8
  br i1 %exitcond119.not, label %for.body57, label %for.cond22.preheader, !llvm.loop !14

for.cond.cleanup28:                               ; preds = %for.body29
  %arrayidx46 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx44, i64 %indvars.iv112
  store i32 %add39, ptr %arrayidx46, align 4, !tbaa !12
  %indvars.iv.next113 = add nuw nsw i64 %indvars.iv112, 1
  %exitcond115.not = icmp eq i64 %indvars.iv.next113, 8
  br i1 %exitcond115.not, label %for.cond.cleanup24, label %for.cond26.preheader, !llvm.loop !15

for.body29:                                       ; preds = %for.cond26.preheader, %for.body29
  %indvars.iv108 = phi i64 [ 0, %for.cond26.preheader ], [ %indvars.iv.next109, %for.body29 ]
  %s.093 = phi i32 [ 0, %for.cond26.preheader ], [ %add39, %for.body29 ]
  %arrayidx33 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx31, i64 %indvars.iv108
  %6 = load i32, ptr %arrayidx33, align 4, !tbaa !12
  %gep = getelementptr inbounds nuw [32 x i8], ptr %invariant.gep, i64 %indvars.iv108
  %7 = load i32, ptr %gep, align 4, !tbaa !12
  %mul38 = mul nsw i32 %7, %6
  %add39 = add nsw i32 %mul38, %s.093
  %indvars.iv.next109 = add nuw nsw i64 %indvars.iv108, 1
  %exitcond111.not = icmp eq i64 %indvars.iv.next109, 8
  br i1 %exitcond111.not, label %for.cond.cleanup28, label %for.body29, !llvm.loop !16

for.cond.cleanup56:                               ; preds = %for.body57
  %8 = load i32, ptr @C, align 16, !tbaa !12
  %9 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 252), align 4, !tbaa !12
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %8, i32 noundef %9, i32 noundef %add62)
  %and = and i32 %add62, 127
  ret i32 %and

for.body57:                                       ; preds = %for.cond.cleanup24, %for.body57
  %indvars.iv120 = phi i64 [ %indvars.iv.next121, %for.body57 ], [ 0, %for.cond.cleanup24 ]
  %tr.097 = phi i32 [ %add62, %for.body57 ], [ 0, %for.cond.cleanup24 ]
  %arrayidx59 = getelementptr inbounds nuw [32 x i8], ptr @C, i64 %indvars.iv120
  %arrayidx61 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx59, i64 %indvars.iv120
  %10 = load i32, ptr %arrayidx61, align 4, !tbaa !12
  %add62 = add nsw i32 %10, %tr.097
  %indvars.iv.next121 = add nuw nsw i64 %indvars.iv120, 1
  %exitcond123.not = icmp eq i64 %indvars.iv.next121, 8
  br i1 %exitcond123.not, label %for.cond.cleanup56, label %for.body57, !llvm.loop !17
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = !{!6, !6, i64 0}
!13 = distinct !{!13, !10, !11}
!14 = distinct !{!14, !10, !11}
!15 = distinct !{!15, !10, !11}
!16 = distinct !{!16, !10, !11}
!17 = distinct !{!17, !10, !11}
