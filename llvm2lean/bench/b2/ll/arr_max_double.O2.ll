; ModuleID = 'arr_max_double.c'
source_filename = "arr_max_double.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local double @arr_max_double(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %0 = load double, ptr %a, align 8, !tbaa !9
  %cmp11 = icmp sgt i32 %n, 1
  br i1 %cmp11, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  %1 = add nsw i64 %wide.trip.count, -1
  %xtraiter = and i64 %1, 3
  %2 = add nsw i32 %n, -2
  %3 = icmp ult i32 %2, 3
  br i1 %3, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %1, -4
  br label %for.body

for.cond.cleanup.loopexit.unr-lcssa:              ; preds = %for.body
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.cond.cleanup, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next.3, %for.cond.cleanup.loopexit.unr-lcssa ]
  %m.012.epil.init = phi double [ %0, %for.body.preheader ], [ %m.1.3, %for.cond.cleanup.loopexit.unr-lcssa ]
  %lcmp.mod16 = icmp ne i64 %xtraiter, 0
  tail call void @llvm.assume(i1 %lcmp.mod16)
  br label %for.body.epil

for.body.epil:                                    ; preds = %for.body.epil, %for.body.epil.preheader
  %indvars.iv.epil = phi i64 [ %indvars.iv.epil.init, %for.body.epil.preheader ], [ %indvars.iv.next.epil, %for.body.epil ]
  %m.012.epil = phi double [ %m.012.epil.init, %for.body.epil.preheader ], [ %m.1.epil, %for.body.epil ]
  %epil.iter = phi i64 [ 0, %for.body.epil.preheader ], [ %epil.iter.next, %for.body.epil ]
  %arrayidx1.epil = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv.epil
  %4 = load double, ptr %arrayidx1.epil, align 8, !tbaa !9
  %cmp2.epil = fcmp ogt double %4, %m.012.epil
  %m.1.epil = select i1 %cmp2.epil, double %4, double %m.012.epil
  %indvars.iv.next.epil = add nuw nsw i64 %indvars.iv.epil, 1
  %epil.iter.next = add i64 %epil.iter, 1
  %epil.iter.cmp.not = icmp eq i64 %epil.iter.next, %xtraiter
  br i1 %epil.iter.cmp.not, label %for.cond.cleanup, label %for.body.epil, !llvm.loop !11

for.cond.cleanup:                                 ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.epil, %entry
  %m.0.lcssa = phi double [ %0, %entry ], [ %m.1.3, %for.cond.cleanup.loopexit.unr-lcssa ], [ %m.1.epil, %for.body.epil ]
  ret double %m.0.lcssa

for.body:                                         ; preds = %for.body, %for.body.preheader.new
  %indvars.iv = phi i64 [ 1, %for.body.preheader.new ], [ %indvars.iv.next.3, %for.body ]
  %m.012 = phi double [ %0, %for.body.preheader.new ], [ %m.1.3, %for.body ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.3, %for.body ]
  %arrayidx1 = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv
  %5 = load double, ptr %arrayidx1, align 8, !tbaa !9
  %cmp2 = fcmp ogt double %5, %m.012
  %m.1 = select i1 %cmp2, double %5, double %m.012
  %6 = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv
  %arrayidx1.1 = getelementptr inbounds nuw i8, ptr %6, i64 8
  %7 = load double, ptr %arrayidx1.1, align 8, !tbaa !9
  %cmp2.1 = fcmp ogt double %7, %m.1
  %m.1.1 = select i1 %cmp2.1, double %7, double %m.1
  %8 = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv
  %arrayidx1.2 = getelementptr inbounds nuw i8, ptr %8, i64 16
  %9 = load double, ptr %arrayidx1.2, align 8, !tbaa !9
  %cmp2.2 = fcmp ogt double %9, %m.1.1
  %m.1.2 = select i1 %cmp2.2, double %9, double %m.1.1
  %10 = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv
  %arrayidx1.3 = getelementptr inbounds nuw i8, ptr %10, i64 24
  %11 = load double, ptr %arrayidx1.3, align 8, !tbaa !9
  %cmp2.3 = fcmp ogt double %11, %m.1.2
  %m.1.3 = select i1 %cmp2.3, double %11, double %m.1.2
  %indvars.iv.next.3 = add nuw nsw i64 %indvars.iv, 4
  %niter.next.3 = add nuw i64 %niter, 4
  %niter.ncmp.3 = icmp eq i64 %niter.next.3, %unroll_iter
  br i1 %niter.ncmp.3, label %for.cond.cleanup.loopexit.unr-lcssa, label %for.body, !llvm.loop !13
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #1

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"double", !7, i64 0}
!11 = distinct !{!11, !12}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !14}
!14 = !{!"llvm.loop.mustprogress"}
