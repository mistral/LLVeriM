; ModuleID = 'src/malloc_null.c'
source_filename = "src/malloc_null.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: noinline nounwind memory(readwrite, argmem: none, target_mem: none) uwtable
define dso_local i32 @fill(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %conv = sext i32 %n to i64
  %mul = shl nsw i64 %conv, 2
  %call = tail call ptr @malloc(i64 noundef %mul) #6
  %cmp23 = icmp sgt i32 %n, 0
  br i1 %cmp23, label %for.body.preheader, label %for.cond.cleanup6

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  %min.iters.check = icmp ult i32 %n, 8
  br i1 %min.iters.check, label %for.body.preheader49, label %vector.ph

vector.ph:                                        ; preds = %for.body.preheader
  %n.vec = and i64 %wide.trip.count, 2147483640
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i64 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.ind = phi <4 x i32> [ <i32 0, i32 1, i32 2, i32 3>, %vector.ph ], [ %vec.ind.next, %vector.body ]
  %step.add = add <4 x i32> %vec.ind, splat (i32 4)
  %0 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %index
  %1 = getelementptr inbounds nuw i8, ptr %0, i64 16
  store <4 x i32> %vec.ind, ptr %0, align 4, !tbaa !9
  store <4 x i32> %step.add, ptr %1, align 4, !tbaa !9
  %index.next = add nuw i64 %index, 8
  %vec.ind.next = add <4 x i32> %vec.ind, splat (i32 8)
  %2 = icmp eq i64 %index.next, %n.vec
  br i1 %2, label %middle.block, label %vector.body, !llvm.loop !10

middle.block:                                     ; preds = %vector.body
  %cmp.n = icmp eq i64 %n.vec, %wide.trip.count
  br i1 %cmp.n, label %for.body7.preheader, label %for.body.preheader49

for.body.preheader49:                             ; preds = %for.body.preheader, %middle.block
  %indvars.iv.ph = phi i64 [ 0, %for.body.preheader ], [ %n.vec, %middle.block ]
  br label %for.body

for.body7.preheader:                              ; preds = %for.body, %middle.block
  %wide.trip.count32 = zext nneg i32 %n to i64
  %min.iters.check35 = icmp ult i32 %n, 8
  br i1 %min.iters.check35, label %for.body7.preheader47, label %vector.ph36

vector.ph36:                                      ; preds = %for.body7.preheader
  %n.vec38 = and i64 %wide.trip.count, 2147483640
  br label %vector.body39

vector.body39:                                    ; preds = %vector.body39, %vector.ph36
  %index40 = phi i64 [ 0, %vector.ph36 ], [ %index.next43, %vector.body39 ]
  %vec.phi = phi <4 x i32> [ zeroinitializer, %vector.ph36 ], [ %5, %vector.body39 ]
  %vec.phi41 = phi <4 x i32> [ zeroinitializer, %vector.ph36 ], [ %6, %vector.body39 ]
  %3 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %index40
  %4 = getelementptr inbounds nuw i8, ptr %3, i64 16
  %wide.load = load <4 x i32>, ptr %3, align 4, !tbaa !9
  %wide.load42 = load <4 x i32>, ptr %4, align 4, !tbaa !9
  %5 = add <4 x i32> %wide.load, %vec.phi
  %6 = add <4 x i32> %wide.load42, %vec.phi41
  %index.next43 = add nuw i64 %index40, 8
  %7 = icmp eq i64 %index.next43, %n.vec38
  br i1 %7, label %middle.block44, label %vector.body39, !llvm.loop !14

middle.block44:                                   ; preds = %vector.body39
  %bin.rdx = add <4 x i32> %6, %5
  %8 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %bin.rdx)
  %cmp.n45 = icmp eq i64 %n.vec38, %wide.trip.count
  br i1 %cmp.n45, label %for.cond.cleanup6, label %for.body7.preheader47

for.body7.preheader47:                            ; preds = %for.body7.preheader, %middle.block44
  %indvars.iv29.ph = phi i64 [ 0, %for.body7.preheader ], [ %n.vec38, %middle.block44 ]
  %s.026.ph = phi i32 [ 0, %for.body7.preheader ], [ %8, %middle.block44 ]
  br label %for.body7

for.body:                                         ; preds = %for.body.preheader49, %for.body
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body ], [ %indvars.iv.ph, %for.body.preheader49 ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv
  %9 = trunc nuw nsw i64 %indvars.iv to i32
  store i32 %9, ptr %arrayidx, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.body7.preheader, label %for.body, !llvm.loop !15

for.cond.cleanup6:                                ; preds = %for.body7, %middle.block44, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %8, %middle.block44 ], [ %add, %for.body7 ]
  tail call void @free(ptr noundef %call)
  ret i32 %s.0.lcssa

for.body7:                                        ; preds = %for.body7.preheader47, %for.body7
  %indvars.iv29 = phi i64 [ %indvars.iv.next30, %for.body7 ], [ %indvars.iv29.ph, %for.body7.preheader47 ]
  %s.026 = phi i32 [ %add, %for.body7 ], [ %s.026.ph, %for.body7.preheader47 ]
  %arrayidx9 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv29
  %10 = load i32, ptr %arrayidx9, align 4, !tbaa !9
  %add = add nsw i32 %10, %s.026
  %indvars.iv.next30 = add nuw nsw i64 %indvars.iv29, 1
  %exitcond33.not = icmp eq i64 %indvars.iv.next30, %wide.trip.count32
  br i1 %exitcond33.not, label %for.cond.cleanup6, label %for.body7, !llvm.loop !16
}

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #1

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #2

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #3 {
entry:
  %call = tail call i32 @fill(i32 noundef 8)
  %call1 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call)
  ret i32 %call
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #5

attributes #0 = { noinline nounwind memory(readwrite, argmem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #6 = { allocsize(0) }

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
!14 = distinct !{!14, !11, !12, !13}
!15 = distinct !{!15, !11, !13, !12}
!16 = distinct !{!16, !11, !13, !12}
