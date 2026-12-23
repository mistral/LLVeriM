; ModuleID = 'src/nested_lex.c'
source_filename = "src/nested_lex.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i32 @nested(i32 noundef %a, i32 noundef %b0) local_unnamed_addr #0 {
entry:
  %cmp.not14 = icmp eq i32 %a, 0
  br i1 %cmp.not14, label %while.end6, label %while.end6.loopexit.split

while.end6.loopexit.split:                        ; preds = %entry
  %0 = add i32 %a, -1
  %1 = add i32 %b0, 1
  %2 = mul i32 %0, %1
  %3 = add i32 %b0, %2
  %4 = add i32 %3, 1
  br label %while.end6

while.end6:                                       ; preds = %while.end6.loopexit.split, %entry
  %steps.0.lcssa = phi i32 [ 0, %entry ], [ %4, %while.end6.loopexit.split ]
  ret i32 %steps.0.lcssa
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #1 {
entry:
  %add = add i32 %argc, 2
  %add1 = add i32 %argc, 3
  %call = tail call i32 @nested(i32 noundef %add, i32 noundef %add1)
  ret i32 %call
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
