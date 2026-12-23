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
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call1, i32 noundef 1, i32 noundef 1)
  %and = and i32 %call, 127
  ret i32 %and
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define internal fastcc i32 @fib(i32 noundef %n) unnamed_addr #1 {
entry:
  %cmp6 = icmp slt i32 %n, 2
  br i1 %cmp6, label %cond.end, label %cond.false

cond.false:                                       ; preds = %entry, %cond.false
  %n.tr8 = phi i32 [ %sub1, %cond.false ], [ %n, %entry ]
  %accumulator.tr7 = phi i32 [ %add, %cond.false ], [ 0, %entry ]
  %sub = add nsw i32 %n.tr8, -1
  %call = tail call fastcc i32 @fib(i32 noundef %sub)
  %sub1 = add nsw i32 %n.tr8, -2
  %add = add i32 %call, %accumulator.tr7
  %cmp = icmp samesign ult i32 %n.tr8, 4
  br i1 %cmp, label %cond.end, label %cond.false

cond.end:                                         ; preds = %cond.false, %entry
  %accumulator.tr.lcssa = phi i32 [ 0, %entry ], [ %add, %cond.false ]
  %n.tr.lcssa = phi i32 [ %n, %entry ], [ %sub1, %cond.false ]
  %accumulator.ret.tr = add i32 %n.tr.lcssa, %accumulator.tr.lcssa
  ret i32 %accumulator.ret.tr
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define internal fastcc i32 @ack(i32 noundef range(i32 0, 3) %m, i32 noundef %n) unnamed_addr #1 {
entry:
  %cmp13 = icmp eq i32 %m, 0
  br i1 %cmp13, label %if.then, label %if.end.peel

if.end.peel:                                      ; preds = %entry
  %cmp1.peel = icmp eq i32 %n, 0
  br i1 %cmp1.peel, label %tailrecurse.backedge.peel, label %if.end3.peel

if.end3.peel:                                     ; preds = %if.end.peel
  %sub5.peel = add i32 %n, -1
  %call6.peel = tail call fastcc i32 @ack(i32 noundef %m, i32 noundef %sub5.peel)
  br label %tailrecurse.backedge.peel

tailrecurse.backedge.peel:                        ; preds = %if.end3.peel, %if.end.peel
  %n.tr.be.peel = phi i32 [ %call6.peel, %if.end3.peel ], [ 1, %if.end.peel ]
  %cmp.peel = icmp eq i32 %m, 1
  br i1 %cmp.peel, label %if.then, label %if.end.preheader.peel.newph

if.end.preheader.peel.newph:                      ; preds = %tailrecurse.backedge.peel
  %cmp1 = icmp eq i32 %n.tr.be.peel, 0
  %sub5 = add i32 %n.tr.be.peel, -1
  br i1 %cmp1, label %if.then, label %if.end3

if.then:                                          ; preds = %if.end3, %if.end.preheader.peel.newph, %tailrecurse.backedge.peel, %entry
  %n.tr.lcssa = phi i32 [ %n, %entry ], [ %n.tr.be.peel, %tailrecurse.backedge.peel ], [ %call6, %if.end3 ], [ 1, %if.end.preheader.peel.newph ]
  %add = add i32 %n.tr.lcssa, 1
  ret i32 %add

if.end3:                                          ; preds = %if.end.preheader.peel.newph
  %call6 = tail call fastcc i32 @ack(i32 noundef 1, i32 noundef %sub5)
  br label %if.then
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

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
