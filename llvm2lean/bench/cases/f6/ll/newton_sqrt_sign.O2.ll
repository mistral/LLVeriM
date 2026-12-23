; ModuleID = 'src/newton_sqrt_sign.c'
source_filename = "src/newton_sqrt_sign.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local double @newton_sqrt(double noundef %a) local_unnamed_addr #0 {
entry:
  %cmp = fcmp ugt double %a, 0.000000e+00
  br i1 %cmp, label %if.end, label %return

if.end:                                           ; preds = %entry
  %cmp1 = fcmp ogt double %a, 1.000000e+00
  %cond = select i1 %cmp1, double %a, double 1.000000e+00
  br label %for.body

for.cond:                                         ; preds = %for.body
  %div.1 = fdiv double %a, %mul
  %sub.1 = fsub double %mul, %div.1
  %mul.1 = fmul double %sub.1, 5.000000e-01
  %cmp3.1 = fcmp une double %mul.1, %mul
  br i1 %cmp3.1, label %for.cond.1, label %return

for.cond.1:                                       ; preds = %for.cond
  %div.2 = fdiv double %a, %mul.1
  %sub.2 = fsub double %mul.1, %div.2
  %mul.2 = fmul double %sub.2, 5.000000e-01
  %cmp3.2 = fcmp une double %mul.2, %mul.1
  br i1 %cmp3.2, label %for.cond.2, label %return

for.cond.2:                                       ; preds = %for.cond.1
  %div.3 = fdiv double %a, %mul.2
  %sub.3 = fsub double %mul.2, %div.3
  %mul.3 = fmul double %sub.3, 5.000000e-01
  %cmp3.3 = fcmp une double %mul.3, %mul.2
  br i1 %cmp3.3, label %for.cond.3, label %return

for.cond.3:                                       ; preds = %for.cond.2
  %inc.3 = add nuw nsw i32 %i.018, 4
  %exitcond.not.3 = icmp eq i32 %inc.3, 64
  br i1 %exitcond.not.3, label %return, label %for.body, !llvm.loop !9

for.body:                                         ; preds = %for.cond.3, %if.end
  %i.018 = phi i32 [ 0, %if.end ], [ %inc.3, %for.cond.3 ]
  %x.017 = phi double [ %cond, %if.end ], [ %mul.3, %for.cond.3 ]
  %div = fdiv double %a, %x.017
  %sub = fsub double %x.017, %div
  %mul = fmul double %sub, 5.000000e-01
  %cmp3 = fcmp une double %mul, %x.017
  br i1 %cmp3, label %for.cond, label %return

return:                                           ; preds = %for.body, %for.cond, %for.cond.1, %for.cond.2, %for.cond.3, %entry
  %retval.0 = phi double [ 0.000000e+00, %entry ], [ %mul.3, %for.cond.3 ], [ %x.017, %for.body ], [ %mul, %for.cond ], [ %mul.2, %for.cond.2 ], [ %mul.1, %for.cond.1 ]
  ret double %retval.0
}

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call double @newton_sqrt(double noundef 2.000000e+00)
  %call1 = tail call double @newton_sqrt(double noundef 9.000000e+00)
  %call2 = tail call double @newton_sqrt(double noundef 1.000000e+10)
  %call3 = tail call double @newton_sqrt(double noundef 2.500000e-01)
  %0 = bitcast double %call to i64
  %shr.i = lshr i64 %0, 32
  %conv.i = trunc nuw i64 %shr.i to i32
  %conv1.i = trunc i64 %0 to i32
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call, i32 noundef %conv.i, i32 noundef %conv1.i)
  %1 = bitcast double %call1 to i64
  %shr.i6 = lshr i64 %1, 32
  %conv.i7 = trunc nuw i64 %shr.i6 to i32
  %conv1.i8 = trunc i64 %1 to i32
  %call.i9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call1, i32 noundef %conv.i7, i32 noundef %conv1.i8)
  %2 = bitcast double %call2 to i64
  %shr.i10 = lshr i64 %2, 32
  %conv.i11 = trunc nuw i64 %shr.i10 to i32
  %conv1.i12 = trunc i64 %2 to i32
  %call.i13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call2, i32 noundef %conv.i11, i32 noundef %conv1.i12)
  %3 = bitcast double %call3 to i64
  %shr.i14 = lshr i64 %3, 32
  %conv.i15 = trunc nuw i64 %shr.i14 to i32
  %conv1.i16 = trunc i64 %3 to i32
  %call.i17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call3, i32 noundef %conv.i15, i32 noundef %conv1.i16)
  %div = fdiv double %call2, 1.000000e+05
  %add = fadd double %call1, %div
  %conv = fptosi double %add to i32
  ret i32 %conv
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
!9 = distinct !{!9, !10}
!10 = !{!"llvm.loop.mustprogress"}
