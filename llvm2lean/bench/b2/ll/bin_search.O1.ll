; ModuleID = 'bin_search.c'
source_filename = "bin_search.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @bin_search(ptr nofree noundef readonly captures(none) %a, i32 noundef %n, i32 noundef %key) local_unnamed_addr #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %cleanup, %entry
  %lo.0 = phi i32 [ 0, %entry ], [ %lo.2, %cleanup ]
  %hi.0 = phi i32 [ %n, %entry ], [ %hi.2, %cleanup ]
  %retval.0 = phi i32 [ undef, %entry ], [ %retval.1, %cleanup ]
  %cmp = icmp slt i32 %lo.0, %hi.0
  br i1 %cmp, label %while.body, label %cleanup9

while.body:                                       ; preds = %while.cond
  %sub = sub nsw i32 %hi.0, %lo.0
  %div20 = lshr i32 %sub, 1
  %add = add nuw nsw i32 %div20, %lo.0
  %idxprom = zext nneg i32 %add to i64
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %cmp1 = icmp slt i32 %0, %key
  br i1 %cmp1, label %if.then, label %if.else

if.then:                                          ; preds = %while.body
  %add2 = add nuw nsw i32 %add, 1
  br label %cleanup

if.else:                                          ; preds = %while.body
  %cmp5 = icmp sgt i32 %0, %key
  br i1 %cmp5, label %if.end8, label %cleanup

if.end8:                                          ; preds = %if.else
  br label %cleanup

cleanup:                                          ; preds = %if.then, %if.else, %if.end8
  %lo.2 = phi i32 [ %lo.0, %if.else ], [ %add2, %if.then ], [ %lo.0, %if.end8 ]
  %hi.2 = phi i32 [ %hi.0, %if.else ], [ %hi.0, %if.then ], [ %add, %if.end8 ]
  %retval.1 = phi i32 [ %add, %if.else ], [ %retval.0, %if.then ], [ %retval.0, %if.end8 ]
  %cond = phi i1 [ false, %if.else ], [ true, %if.then ], [ true, %if.end8 ]
  br i1 %cond, label %while.cond, label %cleanup9, !llvm.loop !10

cleanup9:                                         ; preds = %while.cond, %cleanup
  %retval.2 = phi i32 [ %retval.1, %cleanup ], [ -1, %while.cond ]
  ret i32 %retval.2
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
