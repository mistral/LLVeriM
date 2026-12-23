; ModuleID = 'src/ackermann_noterm.c'
source_filename = "src/ackermann_noterm.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local noundef i32 @ack(i32 noundef %m, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp15 = icmp eq i32 %m, 0
  br i1 %cmp15, label %if.then, label %if.end.lr.ph

if.end.lr.ph:                                     ; preds = %entry, %if.then2
  %n.tr.ph17 = phi i32 [ 1, %if.then2 ], [ %n, %entry ]
  %m.tr.ph16 = phi i32 [ %sub, %if.then2 ], [ %m, %entry ]
  %cmp121 = icmp eq i32 %n.tr.ph17, 0
  br i1 %cmp121, label %if.then2, label %if.end3

if.then:                                          ; preds = %if.then2, %entry
  %n.tr.lcssa = phi i32 [ %n, %entry ], [ 1, %if.then2 ]
  %add = add i32 %n.tr.lcssa, 1
  ret i32 %add

if.then2:                                         ; preds = %if.end3, %if.end.lr.ph
  %sub = add i32 %m.tr.ph16, -1
  %cmp = icmp eq i32 %sub, 0
  br i1 %cmp, label %if.then, label %if.end.lr.ph

if.end3:                                          ; preds = %if.end.lr.ph, %if.end3
  %n.tr1322 = phi i32 [ %call5, %if.end3 ], [ %n.tr.ph17, %if.end.lr.ph ]
  %sub4 = add i32 %n.tr1322, -1
  %call5 = tail call i32 @ack(i32 noundef %m.tr.ph16, i32 noundef %sub4)
  %cmp1 = icmp eq i32 %call5, 0
  br i1 %cmp1, label %if.then2, label %if.end3
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define dso_local noundef i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @ack(i32 noundef 1, i32 noundef 1)
  ret i32 %call
}

attributes #0 = { nofree noinline nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
