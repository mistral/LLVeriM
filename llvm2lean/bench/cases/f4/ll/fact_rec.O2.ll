; ModuleID = 'src/fact_rec.c'
source_filename = "src/fact_rec.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @fact(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp3 = icmp ult i32 %n, 2
  br i1 %cmp3, label %return, label %if.end.preheader

if.end.preheader:                                 ; preds = %entry
  %0 = add i32 %n, -1
  %min.iters.check = icmp ult i32 %n, 9
  br i1 %min.iters.check, label %if.end.preheader7, label %vector.ph

vector.ph:                                        ; preds = %if.end.preheader
  %n.vec = and i32 %0, -8
  %1 = sub i32 %n, %n.vec
  %broadcast.splatinsert = insertelement <4 x i32> poison, i32 %n, i64 0
  %broadcast.splat = shufflevector <4 x i32> %broadcast.splatinsert, <4 x i32> poison, <4 x i32> zeroinitializer
  %2 = add <4 x i32> %broadcast.splat, <i32 0, i32 -1, i32 -2, i32 -3>
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i32 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.ind = phi <4 x i32> [ %2, %vector.ph ], [ %vec.ind.next, %vector.body ]
  %vec.phi = phi <4 x i32> [ splat (i32 1), %vector.ph ], [ %3, %vector.body ]
  %vec.phi6 = phi <4 x i32> [ splat (i32 1), %vector.ph ], [ %4, %vector.body ]
  %step.add = add <4 x i32> %vec.ind, splat (i32 -4)
  %3 = mul <4 x i32> %vec.ind, %vec.phi
  %4 = mul <4 x i32> %step.add, %vec.phi6
  %index.next = add nuw i32 %index, 8
  %vec.ind.next = add <4 x i32> %vec.ind, splat (i32 -8)
  %5 = icmp eq i32 %index.next, %n.vec
  br i1 %5, label %middle.block, label %vector.body, !llvm.loop !9

middle.block:                                     ; preds = %vector.body
  %bin.rdx = mul <4 x i32> %4, %3
  %6 = tail call i32 @llvm.vector.reduce.mul.v4i32(<4 x i32> %bin.rdx)
  %cmp.n = icmp eq i32 %0, %n.vec
  br i1 %cmp.n, label %return, label %if.end.preheader7

if.end.preheader7:                                ; preds = %if.end.preheader, %middle.block
  %n.tr5.ph = phi i32 [ %n, %if.end.preheader ], [ %1, %middle.block ]
  %accumulator.tr4.ph = phi i32 [ 1, %if.end.preheader ], [ %6, %middle.block ]
  br label %if.end

if.end:                                           ; preds = %if.end.preheader7, %if.end
  %n.tr5 = phi i32 [ %sub, %if.end ], [ %n.tr5.ph, %if.end.preheader7 ]
  %accumulator.tr4 = phi i32 [ %mul, %if.end ], [ %accumulator.tr4.ph, %if.end.preheader7 ]
  %sub = add i32 %n.tr5, -1
  %mul = mul i32 %n.tr5, %accumulator.tr4
  %cmp = icmp ult i32 %n.tr5, 3
  br i1 %cmp, label %return, label %if.end, !llvm.loop !12

return:                                           ; preds = %if.end, %middle.block, %entry
  %accumulator.tr.lcssa = phi i32 [ 1, %entry ], [ %6, %middle.block ], [ %mul, %if.end ]
  ret i32 %accumulator.tr.lcssa
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @fact(i32 noundef 5)
  %call1 = tail call i32 @fact(i32 noundef 12)
  %cmp = icmp eq i32 %call1, 479001600
  %conv = zext i1 %cmp to i32
  %call2 = tail call i32 @fact(i32 noundef 0)
  %add = add i32 %call2, %call
  %add3 = add i32 %add, %conv
  ret i32 %add3
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.mul.v4i32(<4 x i32>) #2

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!10 = !{!"llvm.loop.isvectorized", i32 1}
!11 = !{!"llvm.loop.unroll.runtime.disable"}
!12 = distinct !{!12, !11, !10}
