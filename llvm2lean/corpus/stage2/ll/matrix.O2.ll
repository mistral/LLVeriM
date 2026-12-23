; ModuleID = 'src/matrix.c'
source_filename = "src/matrix.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@A = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@B = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@C = internal unnamed_addr global [8 x [8 x i32]] zeroinitializer, align 16
@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  store <4 x i32> <i32 -5, i32 -3, i32 -1, i32 1>, ptr @A, align 16, !tbaa !9
  store <4 x i32> splat (i32 -3), ptr @B, align 16, !tbaa !9
  store <4 x i32> <i32 3, i32 5, i32 7, i32 9>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 16), align 16, !tbaa !9
  store <4 x i32> splat (i32 -3), ptr getelementptr inbounds nuw (i8, ptr @B, i64 16), align 16, !tbaa !9
  store <4 x i32> <i32 -4, i32 -2, i32 0, i32 2>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 32), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 -2, i32 -1, i32 0>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 32), align 16, !tbaa !9
  store <4 x i32> <i32 4, i32 6, i32 8, i32 10>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 48), align 16, !tbaa !9
  store <4 x i32> <i32 1, i32 2, i32 3, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 48), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 -1, i32 1, i32 3>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 64), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 -1, i32 1, i32 3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 64), align 16, !tbaa !9
  store <4 x i32> <i32 5, i32 7, i32 9, i32 11>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 80), align 16, !tbaa !9
  store <4 x i32> <i32 -2, i32 0, i32 2, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 80), align 16, !tbaa !9
  store <4 x i32> <i32 -2, i32 0, i32 2, i32 4>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 96), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 0, i32 3, i32 -1>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 96), align 16, !tbaa !9
  store <4 x i32> <i32 6, i32 8, i32 10, i32 12>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 112), align 16, !tbaa !9
  store <4 x i32> <i32 2, i32 -2, i32 1, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 112), align 16, !tbaa !9
  store <4 x i32> <i32 -1, i32 1, i32 3, i32 5>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 128), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 1, i32 -2, i32 2>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 128), align 16, !tbaa !9
  store <4 x i32> <i32 7, i32 9, i32 11, i32 13>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 144), align 16, !tbaa !9
  store <4 x i32> <i32 -1, i32 3, i32 0, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 144), align 16, !tbaa !9
  store <4 x i32> <i32 0, i32 2, i32 4, i32 6>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 160), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 2, i32 0, i32 -2>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 160), align 16, !tbaa !9
  store <4 x i32> <i32 8, i32 10, i32 12, i32 14>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 176), align 16, !tbaa !9
  store <4 x i32> <i32 3, i32 1, i32 -1, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 176), align 16, !tbaa !9
  store <4 x i32> <i32 1, i32 3, i32 5, i32 7>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 192), align 16, !tbaa !9
  store <4 x i32> <i32 -3, i32 3, i32 2, i32 1>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 192), align 16, !tbaa !9
  store <4 x i32> <i32 9, i32 11, i32 13, i32 15>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 208), align 16, !tbaa !9
  store <4 x i32> <i32 0, i32 -1, i32 -2, i32 -3>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 208), align 16, !tbaa !9
  store <4 x i32> <i32 2, i32 4, i32 6, i32 8>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 224), align 16, !tbaa !9
  store <4 x i32> splat (i32 -3), ptr getelementptr inbounds nuw (i8, ptr @B, i64 224), align 16, !tbaa !9
  store <4 x i32> <i32 10, i32 12, i32 14, i32 16>, ptr getelementptr inbounds nuw (i8, ptr @A, i64 240), align 16, !tbaa !9
  store <4 x i32> splat (i32 -3), ptr getelementptr inbounds nuw (i8, ptr @B, i64 240), align 16, !tbaa !9
  %wide.load = load <4 x i32>, ptr @B, align 16, !tbaa !9
  %wide.load136 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 32), align 16, !tbaa !9
  %wide.load137 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 64), align 16, !tbaa !9
  %wide.load138 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 96), align 16, !tbaa !9
  %wide.load139 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 128), align 16, !tbaa !9
  %wide.load140 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 160), align 16, !tbaa !9
  %wide.load141 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 192), align 16, !tbaa !9
  %wide.load142 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 224), align 16, !tbaa !9
  %wide.load.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 16), align 16, !tbaa !9
  %wide.load136.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 48), align 16, !tbaa !9
  %wide.load137.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 80), align 16, !tbaa !9
  %wide.load138.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 112), align 16, !tbaa !9
  %wide.load139.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 144), align 16, !tbaa !9
  %wide.load140.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 176), align 16, !tbaa !9
  %wide.load141.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 208), align 16, !tbaa !9
  %wide.load142.1 = load <4 x i32>, ptr getelementptr inbounds nuw (i8, ptr @B, i64 240), align 16, !tbaa !9
  br label %for.cond22.preheader

for.cond22.preheader:                             ; preds = %entry, %for.cond22.preheader
  %indvars.iv107 = phi i64 [ 0, %entry ], [ %indvars.iv.next108, %for.cond22.preheader ]
  %arrayidx31 = getelementptr inbounds nuw [32 x i8], ptr @A, i64 %indvars.iv107
  %arrayidx33.7.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 28
  %.pre121 = load i32, ptr %arrayidx33.7.phi.trans.insert, align 4, !tbaa !9
  %broadcast.splatinsert134 = insertelement <4 x i32> poison, i32 %.pre121, i64 0
  %broadcast.splat135 = shufflevector <4 x i32> %broadcast.splatinsert134, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.6.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 24
  %.pre120 = load i32, ptr %arrayidx33.6.phi.trans.insert, align 8, !tbaa !9
  %broadcast.splatinsert132 = insertelement <4 x i32> poison, i32 %.pre120, i64 0
  %broadcast.splat133 = shufflevector <4 x i32> %broadcast.splatinsert132, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.5.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 20
  %.pre119 = load i32, ptr %arrayidx33.5.phi.trans.insert, align 4, !tbaa !9
  %broadcast.splatinsert130 = insertelement <4 x i32> poison, i32 %.pre119, i64 0
  %broadcast.splat131 = shufflevector <4 x i32> %broadcast.splatinsert130, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.4.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 16
  %.pre118 = load i32, ptr %arrayidx33.4.phi.trans.insert, align 16, !tbaa !9
  %broadcast.splatinsert128 = insertelement <4 x i32> poison, i32 %.pre118, i64 0
  %broadcast.splat129 = shufflevector <4 x i32> %broadcast.splatinsert128, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.3.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 12
  %.pre117 = load i32, ptr %arrayidx33.3.phi.trans.insert, align 4, !tbaa !9
  %broadcast.splatinsert126 = insertelement <4 x i32> poison, i32 %.pre117, i64 0
  %broadcast.splat127 = shufflevector <4 x i32> %broadcast.splatinsert126, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.2.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 8
  %.pre116 = load i32, ptr %arrayidx33.2.phi.trans.insert, align 8, !tbaa !9
  %broadcast.splatinsert124 = insertelement <4 x i32> poison, i32 %.pre116, i64 0
  %broadcast.splat125 = shufflevector <4 x i32> %broadcast.splatinsert124, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx33.1.phi.trans.insert = getelementptr inbounds nuw i8, ptr %arrayidx31, i64 4
  %.pre115 = load i32, ptr %arrayidx33.1.phi.trans.insert, align 4, !tbaa !9
  %broadcast.splatinsert122 = insertelement <4 x i32> poison, i32 %.pre115, i64 0
  %broadcast.splat123 = shufflevector <4 x i32> %broadcast.splatinsert122, <4 x i32> poison, <4 x i32> zeroinitializer
  %.pre = load i32, ptr %arrayidx31, align 16, !tbaa !9
  %broadcast.splatinsert = insertelement <4 x i32> poison, i32 %.pre, i64 0
  %broadcast.splat = shufflevector <4 x i32> %broadcast.splatinsert, <4 x i32> poison, <4 x i32> zeroinitializer
  %arrayidx44 = getelementptr inbounds nuw [32 x i8], ptr @C, i64 %indvars.iv107
  %0 = mul nsw <4 x i32> %wide.load, %broadcast.splat
  %1 = mul nsw <4 x i32> %wide.load136, %broadcast.splat123
  %2 = add nsw <4 x i32> %1, %0
  %3 = mul nsw <4 x i32> %wide.load137, %broadcast.splat125
  %4 = add nsw <4 x i32> %3, %2
  %5 = mul nsw <4 x i32> %wide.load138, %broadcast.splat127
  %6 = add nsw <4 x i32> %5, %4
  %7 = mul nsw <4 x i32> %wide.load139, %broadcast.splat129
  %8 = add nsw <4 x i32> %7, %6
  %9 = mul nsw <4 x i32> %wide.load140, %broadcast.splat131
  %10 = add nsw <4 x i32> %9, %8
  %11 = mul nsw <4 x i32> %wide.load141, %broadcast.splat133
  %12 = add nsw <4 x i32> %11, %10
  %13 = mul nsw <4 x i32> %wide.load142, %broadcast.splat135
  %14 = add nsw <4 x i32> %13, %12
  store <4 x i32> %14, ptr %arrayidx44, align 16, !tbaa !9
  %15 = mul nsw <4 x i32> %wide.load.1, %broadcast.splat
  %16 = mul nsw <4 x i32> %wide.load136.1, %broadcast.splat123
  %17 = add nsw <4 x i32> %16, %15
  %18 = mul nsw <4 x i32> %wide.load137.1, %broadcast.splat125
  %19 = add nsw <4 x i32> %18, %17
  %20 = mul nsw <4 x i32> %wide.load138.1, %broadcast.splat127
  %21 = add nsw <4 x i32> %20, %19
  %22 = mul nsw <4 x i32> %wide.load139.1, %broadcast.splat129
  %23 = add nsw <4 x i32> %22, %21
  %24 = mul nsw <4 x i32> %wide.load140.1, %broadcast.splat131
  %25 = add nsw <4 x i32> %24, %23
  %26 = mul nsw <4 x i32> %wide.load141.1, %broadcast.splat133
  %27 = add nsw <4 x i32> %26, %25
  %28 = mul nsw <4 x i32> %wide.load142.1, %broadcast.splat135
  %29 = add nsw <4 x i32> %28, %27
  %30 = getelementptr inbounds nuw i8, ptr %arrayidx44, i64 16
  store <4 x i32> %29, ptr %30, align 16, !tbaa !9
  %indvars.iv.next108 = add nuw nsw i64 %indvars.iv107, 1
  %exitcond110.not = icmp eq i64 %indvars.iv.next108, 8
  br i1 %exitcond110.not, label %for.body57.preheader, label %for.cond22.preheader, !llvm.loop !10

for.body57.preheader:                             ; preds = %for.cond22.preheader
  %31 = load i32, ptr @C, align 16, !tbaa !9
  %32 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 36), align 4, !tbaa !9
  %add62.1 = add nsw i32 %32, %31
  %33 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 72), align 8, !tbaa !9
  %add62.2 = add nsw i32 %33, %add62.1
  %34 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 108), align 4, !tbaa !9
  %add62.3 = add nsw i32 %34, %add62.2
  %35 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 144), align 16, !tbaa !9
  %add62.4 = add nsw i32 %35, %add62.3
  %36 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 180), align 4, !tbaa !9
  %add62.5 = add nsw i32 %36, %add62.4
  %37 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 216), align 8, !tbaa !9
  %add62.6 = add nsw i32 %37, %add62.5
  %38 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 252), align 4, !tbaa !9
  %add62.7 = add nsw i32 %38, %add62.6
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %31, i32 noundef %38, i32 noundef %add62.7)
  %and = and i32 %add62.7, 127
  ret i32 %and
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
