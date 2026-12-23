; ModuleID = 'src/recursion.c'
source_filename = "src/recursion.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %u %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call fastcc i32 @fib(i32 noundef 18)
  %call1 = tail call fastcc i32 @ack(i32 noundef 2, i32 noundef 3)
  %call2 = tail call fastcc i32 @is_even(i32 noundef 100)
  %call.i = tail call fastcc i32 @is_even(i32 noundef 76), !inline_history !9
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call1, i32 noundef %call2, i32 noundef %call.i)
  %and = and i32 %call, 127
  ret i32 %and
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define internal fastcc i32 @fib(i32 noundef %n) unnamed_addr #1 {
entry:
  br label %tailrecurse

tailrecurse:                                      ; preds = %cond.false, %entry
  %accumulator.tr = phi i32 [ 0, %entry ], [ %add, %cond.false ]
  %n.tr = phi i32 [ %n, %entry ], [ %sub1, %cond.false ]
  %cmp = icmp slt i32 %n.tr, 2
  br i1 %cmp, label %cond.end, label %cond.false

cond.false:                                       ; preds = %tailrecurse
  %sub = add nsw i32 %n.tr, -1
  %call = tail call fastcc i32 @fib(i32 noundef %sub)
  %sub1 = add nsw i32 %n.tr, -2
  %add = add i32 %accumulator.tr, %call
  br label %tailrecurse

cond.end:                                         ; preds = %tailrecurse
  %accumulator.ret.tr = add i32 %accumulator.tr, %n.tr
  ret i32 %accumulator.ret.tr
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define internal fastcc i32 @ack(i32 noundef range(i32 0, 3) %m, i32 noundef %n) unnamed_addr #1 {
entry:
  br label %tailrecurse

tailrecurse:                                      ; preds = %if.end, %if.end3, %entry
  %m.tr = phi i32 [ %m, %entry ], [ %sub, %if.end3 ], [ %sub, %if.end ]
  %n.tr = phi i32 [ %n, %entry ], [ %call6, %if.end3 ], [ 1, %if.end ]
  %cmp = icmp eq i32 %m.tr, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %tailrecurse
  %add = add i32 %n.tr, 1
  ret i32 %add

if.end:                                           ; preds = %tailrecurse
  %cmp1 = icmp eq i32 %n.tr, 0
  %sub = add nsw i32 %m.tr, -1
  br i1 %cmp1, label %tailrecurse, label %if.end3

if.end3:                                          ; preds = %if.end
  %sub5 = add i32 %n.tr, -1
  %call6 = tail call fastcc i32 @ack(i32 noundef %m.tr, i32 noundef %sub5)
  br label %tailrecurse
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define internal fastcc range(i32 0, 2) i32 @is_even(i32 noundef %n) unnamed_addr #1 {
entry:
  br label %tailrecurse

tailrecurse:                                      ; preds = %cond.false.i, %entry
  %n.tr = phi i32 [ %n, %entry ], [ %sub.i, %cond.false.i ]
  switch i32 %n.tr, label %cond.false.i [
    i32 0, label %cond.end
    i32 1, label %cond.end.fold.split
  ]

cond.false.i:                                     ; preds = %tailrecurse
  %sub.i = add nsw i32 %n.tr, -2
  br label %tailrecurse

cond.end.fold.split:                              ; preds = %tailrecurse
  br label %cond.end

cond.end:                                         ; preds = %tailrecurse, %cond.end.fold.split
  %cond = phi i32 [ 1, %tailrecurse ], [ 0, %cond.end.fold.split ]
  ret i32 %cond
}

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = distinct !{null}
