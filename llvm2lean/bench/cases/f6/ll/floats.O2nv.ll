; ModuleID = 'src/floats.c'
source_filename = "src/floats.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.c = private unnamed_addr constant [4 x double] [double 1.000000e+00, double -2.500000e+00, double 5.000000e-01, double 1.250000e-01], align 16
@.str = private unnamed_addr constant [19 x i8] c"%f %f %d %u %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %horner.exit
  %sub = add nsw i32 %argc, -1
  %conv3 = sitofp i32 %sub to double
  %div = fdiv double 1.000000e+00, %conv3
  %div4 = fdiv double %conv3, %conv3
  %cmp6 = fcmp uno double %div4, 0.000000e+00
  %conv7 = zext i1 %cmp6 to i32
  %cmp8 = fcmp ogt double %div, 1.000000e+308
  %conv9 = zext i1 %cmp8 to i32
  %call10 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %add, double noundef f0x3FD5555560000000, i32 noundef -7, i32 noundef 3, i32 noundef %conv9, i32 noundef %conv7)
  %conv11 = fptosi double %add to i32
  %and = and i32 %conv11, 127
  ret i32 %and

for.body:                                         ; preds = %entry, %horner.exit
  %s.021 = phi double [ 0.000000e+00, %entry ], [ %add, %horner.exit ]
  %i.020 = phi i32 [ 0, %entry ], [ %inc, %horner.exit ]
  %conv = uitofp nneg i32 %i.020 to double
  %mul = fmul nnan double %conv, 2.500000e-01
  br label %for.body.i

for.body.i:                                       ; preds = %for.body.i, %for.body
  %indvars.iv.i = phi i64 [ 3, %for.body ], [ %indvars.iv.next.i, %for.body.i ]
  %r.04.i = phi double [ 0.000000e+00, %for.body ], [ %1, %for.body.i ]
  %arrayidx.i = getelementptr inbounds nuw [8 x i8], ptr @__const.main.c, i64 %indvars.iv.i
  %0 = load double, ptr %arrayidx.i, align 8, !tbaa !9
  %1 = tail call double @llvm.fmuladd.f64(double %r.04.i, double %mul, double %0)
  %indvars.iv.next.i = add nsw i64 %indvars.iv.i, -1
  %cmp.not.i = icmp eq i64 %indvars.iv.i, 0
  br i1 %cmp.not.i, label %horner.exit, label %for.body.i, !llvm.loop !11

horner.exit:                                      ; preds = %for.body.i
  %add = fadd double %s.021, %1
  %inc = add nuw nsw i32 %i.020, 1
  %exitcond.not = icmp eq i32 %inc, 10
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !14
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #2

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"double", !7, i64 0}
!11 = distinct !{!11, !12, !13}
!12 = !{!"llvm.loop.mustprogress"}
!13 = !{!"llvm.loop.unroll.disable"}
!14 = distinct !{!14, !12, !13}
