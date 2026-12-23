; ModuleID = 'src/isqrt_newton.c'
source_filename = "src/isqrt_newton.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%u %u %u\0A\00", align 1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local range(i32 0, -2147483647) i32 @isqrt(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp = icmp ult i32 %n, 2
  br i1 %cmp, label %return, label %if.end

if.end:                                           ; preds = %entry
  %div14 = lshr i32 %n, 1
  %add = sub i32 %n, %div14
  %cmp116 = icmp ult i32 %add, %n
  br i1 %cmp116, label %while.body, label %return

while.body:                                       ; preds = %if.end, %while.body
  %y.017 = phi i32 [ %div415, %while.body ], [ %add, %if.end ]
  %div2 = udiv i32 %n, %y.017
  %add3 = add i32 %div2, %y.017
  %div415 = lshr i32 %add3, 1
  %cmp1 = icmp ult i32 %div415, %y.017
  br i1 %cmp1, label %while.body, label %return, !llvm.loop !9

return:                                           ; preds = %while.body, %if.end, %entry
  %retval.0 = phi i32 [ %n, %entry ], [ %n, %if.end ], [ %y.017, %while.body ]
  ret i32 %retval.0
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 256) i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #1 {
entry:
  %add = add i32 %argc, 2
  %call = tail call i32 @isqrt(i32 noundef %add)
  %add1 = add i32 %argc, 99
  %call2 = tail call i32 @isqrt(i32 noundef %add1)
  %mul = mul i32 %argc, 999999
  %call3 = tail call i32 @isqrt(i32 noundef %mul)
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call2, i32 noundef %call3)
  %add5 = add i32 %call2, %call
  %add6 = add i32 %add5, %call3
  %and = and i32 %add6, 255
  ret i32 %and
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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
