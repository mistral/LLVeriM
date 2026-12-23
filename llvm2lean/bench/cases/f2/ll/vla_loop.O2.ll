; ModuleID = 'src/vla_loop.c'
source_filename = "src/vla_loop.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree noinline norecurse nosync nounwind uwtable
define dso_local i32 @tri(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp.not32 = icmp slt i32 %n, 1
  br i1 %cmp.not32, label %for.cond.cleanup, label %for.body.preheader

for.body.preheader:                               ; preds = %entry
  %0 = add nuw i32 %n, 1
  %wide.trip.count44 = zext i32 %0 to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.cond.cleanup8, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add12.lcssa, %for.cond.cleanup8 ]
  ret i32 %s.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.cond.cleanup8
  %indvars.iv41 = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next42, %for.cond.cleanup8 ]
  %s.034 = phi i32 [ 0, %for.body.preheader ], [ %add12.lcssa, %for.cond.cleanup8 ]
  %1 = tail call ptr @llvm.stacksave.p0()
  %vla = alloca i32, i64 %indvars.iv41, align 16
  %min.iters.check49 = icmp samesign ult i64 %indvars.iv41, 8
  br i1 %min.iters.check49, label %for.body4.preheader, label %vector.ph50

vector.ph50:                                      ; preds = %for.body
  %n.vec52 = and i64 %indvars.iv41, 9223372036854775800
  br label %vector.body53

vector.body53:                                    ; preds = %vector.body53, %vector.ph50
  %index54 = phi i64 [ 0, %vector.ph50 ], [ %index.next55, %vector.body53 ]
  %vec.ind = phi <4 x i64> [ <i64 0, i64 1, i64 2, i64 3>, %vector.ph50 ], [ %vec.ind.next, %vector.body53 ]
  %2 = getelementptr inbounds nuw [4 x i8], ptr %vla, i64 %index54
  %3 = trunc <4 x i64> %vec.ind to <4 x i32>
  %4 = add <4 x i32> %3, splat (i32 1)
  %5 = trunc <4 x i64> %vec.ind to <4 x i32>
  %6 = add <4 x i32> %5, splat (i32 5)
  %7 = getelementptr inbounds nuw i8, ptr %2, i64 16
  store <4 x i32> %4, ptr %2, align 16, !tbaa !9
  store <4 x i32> %6, ptr %7, align 16, !tbaa !9
  %index.next55 = add nuw i64 %index54, 8
  %vec.ind.next = add nuw <4 x i64> %vec.ind, splat (i64 8)
  %8 = icmp eq i64 %index.next55, %n.vec52
  br i1 %8, label %middle.block56, label %vector.body53, !llvm.loop !10

middle.block56:                                   ; preds = %vector.body53
  %cmp.n57 = icmp eq i64 %indvars.iv41, %n.vec52
  br i1 %cmp.n57, label %for.body9.preheader, label %for.body4.preheader

for.body4.preheader:                              ; preds = %for.body, %middle.block56
  %indvars.iv.ph = phi i64 [ 0, %for.body ], [ %n.vec52, %middle.block56 ]
  br label %for.body4

for.body4:                                        ; preds = %for.body4.preheader, %for.body4
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body4 ], [ %indvars.iv.ph, %for.body4.preheader ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %vla, i64 %indvars.iv
  %9 = trunc nuw nsw i64 %indvars.iv.next to i32
  store i32 %9, ptr %arrayidx, align 4, !tbaa !9
  %exitcond.not = icmp eq i64 %indvars.iv.next, %indvars.iv41
  br i1 %exitcond.not, label %for.body9.preheader, label %for.body4, !llvm.loop !14

for.body9.preheader:                              ; preds = %for.body4, %middle.block56
  %min.iters.check = icmp samesign ult i64 %indvars.iv41, 8
  br i1 %min.iters.check, label %for.body9.preheader59, label %vector.ph

vector.ph:                                        ; preds = %for.body9.preheader
  %n.vec = and i64 %indvars.iv41, 9223372036854775800
  %10 = insertelement <4 x i32> <i32 poison, i32 0, i32 0, i32 0>, i32 %s.034, i64 0
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i64 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.phi = phi <4 x i32> [ %10, %vector.ph ], [ %13, %vector.body ]
  %vec.phi46 = phi <4 x i32> [ zeroinitializer, %vector.ph ], [ %14, %vector.body ]
  %11 = getelementptr inbounds nuw [4 x i8], ptr %vla, i64 %index
  %12 = getelementptr inbounds nuw i8, ptr %11, i64 16
  %wide.load = load <4 x i32>, ptr %11, align 16, !tbaa !9
  %wide.load47 = load <4 x i32>, ptr %12, align 16, !tbaa !9
  %13 = add <4 x i32> %wide.load, %vec.phi
  %14 = add <4 x i32> %wide.load47, %vec.phi46
  %index.next = add nuw i64 %index, 8
  %15 = icmp eq i64 %index.next, %n.vec
  br i1 %15, label %middle.block, label %vector.body, !llvm.loop !15

middle.block:                                     ; preds = %vector.body
  %bin.rdx = add <4 x i32> %14, %13
  %16 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %bin.rdx)
  %cmp.n = icmp eq i64 %indvars.iv41, %n.vec
  br i1 %cmp.n, label %for.cond.cleanup8, label %for.body9.preheader59

for.body9.preheader59:                            ; preds = %for.body9.preheader, %middle.block
  %indvars.iv36.ph = phi i64 [ 0, %for.body9.preheader ], [ %n.vec, %middle.block ]
  %s.130.ph = phi i32 [ %s.034, %for.body9.preheader ], [ %16, %middle.block ]
  br label %for.body9

for.cond.cleanup8:                                ; preds = %for.body9, %middle.block
  %add12.lcssa = phi i32 [ %16, %middle.block ], [ %add12, %for.body9 ]
  call void @llvm.stackrestore.p0(ptr %1)
  %indvars.iv.next42 = add nuw nsw i64 %indvars.iv41, 1
  %exitcond45.not = icmp eq i64 %indvars.iv.next42, %wide.trip.count44
  br i1 %exitcond45.not, label %for.cond.cleanup, label %for.body, !llvm.loop !16

for.body9:                                        ; preds = %for.body9.preheader59, %for.body9
  %indvars.iv36 = phi i64 [ %indvars.iv.next37, %for.body9 ], [ %indvars.iv36.ph, %for.body9.preheader59 ]
  %s.130 = phi i32 [ %add12, %for.body9 ], [ %s.130.ph, %for.body9.preheader59 ]
  %arrayidx11 = getelementptr inbounds nuw [4 x i8], ptr %vla, i64 %indvars.iv36
  %17 = load i32, ptr %arrayidx11, align 4, !tbaa !9
  %add12 = add nsw i32 %17, %s.130
  %indvars.iv.next37 = add nuw nsw i64 %indvars.iv36, 1
  %exitcond40.not = icmp eq i64 %indvars.iv.next37, %indvars.iv41
  br i1 %exitcond40.not, label %for.cond.cleanup8, label %for.body9, !llvm.loop !17
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare ptr @llvm.stacksave.p0() #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.stackrestore.p0(ptr) #1

; Function Attrs: nofree norecurse nosync nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %call = tail call i32 @tri(i32 noundef 6)
  ret i32 %call
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #3

attributes #0 = { nofree noinline norecurse nosync nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #2 = { nofree norecurse nosync nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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
!10 = distinct !{!10, !11, !12, !13}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.isvectorized", i32 1}
!13 = !{!"llvm.loop.unroll.runtime.disable"}
!14 = distinct !{!14, !11, !13, !12}
!15 = distinct !{!15, !11, !12, !13}
!16 = distinct !{!16, !11}
!17 = distinct !{!17, !11, !13, !12}
