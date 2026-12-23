; ModuleID = 'src/collatz.c'
source_filename = "src/collatz.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%u %u\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %steps.exit
  %call3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %spec.select, i32 noundef %spec.select10)
  %and = and i32 %spec.select10, 127
  ret i32 %and

for.body:                                         ; preds = %entry, %steps.exit
  %indvars.iv = phi i64 [ 1, %entry ], [ %indvars.iv.next, %steps.exit ]
  %best.013 = phi i32 [ 0, %entry ], [ %spec.select10, %steps.exit ]
  %arg.011 = phi i32 [ 0, %entry ], [ %spec.select, %steps.exit ]
  %cmp.not6.i = icmp eq i64 %indvars.iv, 1
  br i1 %cmp.not6.i, label %steps.exit, label %while.body.i

while.body.i:                                     ; preds = %for.body, %while.body.i
  %s.08.i = phi i32 [ %inc.i, %while.body.i ], [ 0, %for.body ]
  %n.addr.07.i = phi i64 [ %cond.i, %while.body.i ], [ %indvars.iv, %for.body ]
  %and.i = and i64 %n.addr.07.i, 1
  %tobool.not.i = icmp eq i64 %and.i, 0
  %mul.i = mul i64 %n.addr.07.i, 3
  %add.i = add i64 %mul.i, 1
  %div5.i = lshr exact i64 %n.addr.07.i, 1
  %cond.i = select i1 %tobool.not.i, i64 %div5.i, i64 %add.i
  %inc.i = add i32 %s.08.i, 1
  %cmp.not.i = icmp eq i64 %cond.i, 1
  br i1 %cmp.not.i, label %steps.exit, label %while.body.i, !llvm.loop !9

steps.exit:                                       ; preds = %while.body.i, %for.body
  %s.0.lcssa.i = phi i32 [ 0, %for.body ], [ %inc.i, %while.body.i ]
  %cmp1 = icmp ugt i32 %s.0.lcssa.i, %best.013
  %0 = trunc nuw nsw i64 %indvars.iv to i32
  %spec.select = select i1 %cmp1, i32 %0, i32 %arg.011
  %spec.select10 = tail call i32 @llvm.umax.i32(i32 %s.0.lcssa.i, i32 %best.013)
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 3000
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !12
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.umax.i32(i32, i32) #2

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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
!12 = distinct !{!12, !10, !11}
