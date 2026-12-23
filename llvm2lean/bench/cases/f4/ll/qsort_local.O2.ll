; ModuleID = 'src/qsort_local.c'
source_filename = "src/qsort_local.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [6 x i32] [i32 5, i32 -3, i32 9, i32 0, i32 9, i32 -7], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local void @qsort(ptr noundef %base, i64 noundef %n, i64 noundef %sz, ptr nofree noundef readonly captures(none) %cmp) local_unnamed_addr #0 {
entry:
  %cmp159 = icmp ugt i64 %n, 1
  br i1 %cmp159, label %for.cond2.preheader.lr.ph, label %for.cond.cleanup

for.cond2.preheader.lr.ph:                        ; preds = %entry
  %cmp1055.not = icmp eq i64 %sz, 0
  %min.iters.check = icmp ult i64 %sz, 4
  %min.iters.check66 = icmp ult i64 %sz, 32
  %n.mod.vf = and i64 %sz, 28
  %n.vec = and i64 %sz, -32
  %cmp.n = icmp eq i64 %sz, %n.vec
  %min.epilog.iters.check = icmp eq i64 %n.mod.vf, 0
  %n.vec71 = and i64 %sz, -4
  %cmp.n76 = icmp eq i64 %sz, %n.vec71
  br label %land.rhs.preheader

land.rhs.preheader:                               ; preds = %for.cond.cleanup7, %for.cond2.preheader.lr.ph
  %i.060 = phi i64 [ 1, %for.cond2.preheader.lr.ph ], [ %inc28, %for.cond.cleanup7 ]
  br label %land.rhs

for.cond.cleanup:                                 ; preds = %for.cond.cleanup7, %entry
  ret void

for.cond2.loopexit:                               ; preds = %for.body12, %middle.block, %vec.epilog.middle.block, %for.cond9.preheader
  %cmp3.not = icmp eq i64 %sub, 0
  br i1 %cmp3.not, label %for.cond.cleanup7, label %land.rhs, !llvm.loop !9

land.rhs:                                         ; preds = %land.rhs.preheader, %for.cond2.loopexit
  %j.058 = phi i64 [ %sub, %for.cond2.loopexit ], [ %i.060, %land.rhs.preheader ]
  %sub = add i64 %j.058, -1
  %mul = mul i64 %sub, %sz
  %add.ptr = getelementptr inbounds nuw i8, ptr %base, i64 %mul
  %mul4 = mul i64 %j.058, %sz
  %add.ptr5 = getelementptr inbounds nuw i8, ptr %base, i64 %mul4
  %call = tail call i32 %cmp(ptr noundef %add.ptr, ptr noundef %add.ptr5) #5
  %cmp6 = icmp sgt i32 %call, 0
  br i1 %cmp6, label %for.cond9.preheader, label %for.cond.cleanup7

for.cond9.preheader:                              ; preds = %land.rhs
  br i1 %cmp1055.not, label %for.cond2.loopexit, label %iter.check

iter.check:                                       ; preds = %for.cond9.preheader
  br i1 %min.iters.check, label %for.body12.preheader, label %vector.main.loop.iter.check

vector.main.loop.iter.check:                      ; preds = %iter.check
  br i1 %min.iters.check66, label %vec.epilog.ph, label %vector.body

vector.body:                                      ; preds = %vector.main.loop.iter.check, %vector.body
  %index = phi i64 [ %index.next, %vector.body ], [ 0, %vector.main.loop.iter.check ]
  %0 = getelementptr i8, ptr %add.ptr, i64 %index
  %1 = getelementptr i8, ptr %0, i64 16
  %wide.load = load <16 x i8>, ptr %0, align 1, !tbaa !11
  %wide.load67 = load <16 x i8>, ptr %1, align 1, !tbaa !11
  %2 = getelementptr i8, ptr %add.ptr5, i64 %index
  %3 = getelementptr i8, ptr %2, i64 16
  %wide.load68 = load <16 x i8>, ptr %2, align 1, !tbaa !11
  %wide.load69 = load <16 x i8>, ptr %3, align 1, !tbaa !11
  store <16 x i8> %wide.load68, ptr %0, align 1, !tbaa !11
  store <16 x i8> %wide.load69, ptr %1, align 1, !tbaa !11
  store <16 x i8> %wide.load, ptr %2, align 1, !tbaa !11
  store <16 x i8> %wide.load67, ptr %3, align 1, !tbaa !11
  %index.next = add nuw i64 %index, 32
  %4 = icmp eq i64 %index.next, %n.vec
  br i1 %4, label %middle.block, label %vector.body, !llvm.loop !12

middle.block:                                     ; preds = %vector.body
  br i1 %cmp.n, label %for.cond2.loopexit, label %vec.epilog.iter.check

vec.epilog.iter.check:                            ; preds = %middle.block
  br i1 %min.epilog.iters.check, label %for.body12.preheader, label %vec.epilog.ph, !prof !15

vec.epilog.ph:                                    ; preds = %vector.main.loop.iter.check, %vec.epilog.iter.check
  %vec.epilog.resume.val = phi i64 [ %n.vec, %vec.epilog.iter.check ], [ 0, %vector.main.loop.iter.check ]
  br label %vec.epilog.vector.body

vec.epilog.vector.body:                           ; preds = %vec.epilog.vector.body, %vec.epilog.ph
  %index72 = phi i64 [ %vec.epilog.resume.val, %vec.epilog.ph ], [ %index.next75, %vec.epilog.vector.body ]
  %5 = getelementptr i8, ptr %add.ptr, i64 %index72
  %wide.load73 = load <4 x i8>, ptr %5, align 1, !tbaa !11
  %6 = getelementptr i8, ptr %add.ptr5, i64 %index72
  %wide.load74 = load <4 x i8>, ptr %6, align 1, !tbaa !11
  store <4 x i8> %wide.load74, ptr %5, align 1, !tbaa !11
  store <4 x i8> %wide.load73, ptr %6, align 1, !tbaa !11
  %index.next75 = add nuw i64 %index72, 4
  %7 = icmp eq i64 %index.next75, %n.vec71
  br i1 %7, label %vec.epilog.middle.block, label %vec.epilog.vector.body, !llvm.loop !16

vec.epilog.middle.block:                          ; preds = %vec.epilog.vector.body
  br i1 %cmp.n76, label %for.cond2.loopexit, label %for.body12.preheader

for.body12.preheader:                             ; preds = %iter.check, %vec.epilog.iter.check, %vec.epilog.middle.block
  %k.056.ph = phi i64 [ 0, %iter.check ], [ %n.vec, %vec.epilog.iter.check ], [ %n.vec71, %vec.epilog.middle.block ]
  br label %for.body12

for.cond.cleanup7:                                ; preds = %land.rhs, %for.cond2.loopexit
  %inc28 = add nuw i64 %i.060, 1
  %exitcond65.not = icmp eq i64 %inc28, %n
  br i1 %exitcond65.not, label %for.cond.cleanup, label %land.rhs.preheader, !llvm.loop !17

for.body12:                                       ; preds = %for.body12.preheader, %for.body12
  %k.056 = phi i64 [ %inc, %for.body12 ], [ %k.056.ph, %for.body12.preheader ]
  %arrayidx = getelementptr i8, ptr %add.ptr, i64 %k.056
  %8 = load i8, ptr %arrayidx, align 1, !tbaa !11
  %arrayidx17 = getelementptr i8, ptr %add.ptr5, i64 %k.056
  %9 = load i8, ptr %arrayidx17, align 1, !tbaa !11
  store i8 %9, ptr %arrayidx, align 1, !tbaa !11
  store i8 %8, ptr %arrayidx17, align 1, !tbaa !11
  %inc = add nuw i64 %k.056, 1
  %exitcond.not = icmp eq i64 %inc, %sz
  br i1 %exitcond.not, label %for.cond2.loopexit, label %for.body12, !llvm.loop !18
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local range(i32 -1, 2) i32 @cmp_int(ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) #2 {
entry:
  %0 = load i32, ptr %a, align 4, !tbaa !19
  %1 = load i32, ptr %b, align 4, !tbaa !19
  %sub = tail call i32 @llvm.scmp.i32.i32(i32 %0, i32 %1)
  ret i32 %sub
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #3 {
entry:
  %a = alloca [6 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #5
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(24) %a, ptr noundef nonnull align 16 dereferenceable(24) @__const.main.a, i64 24, i1 false)
  call void @qsort(ptr noundef nonnull %a, i64 noundef 6, i64 noundef 4, ptr noundef nonnull @cmp_int)
  %0 = getelementptr inbounds nuw i8, ptr %a, i64 4
  %1 = load i32, ptr %a, align 16, !tbaa !19
  %2 = getelementptr inbounds nuw i8, ptr %a, i64 8
  %3 = getelementptr inbounds nuw i8, ptr %a, i64 20
  %4 = load i32, ptr %0, align 4, !tbaa !19
  %5 = load <4 x i32>, ptr %0, align 4, !tbaa !19
  %cmp3.not = icmp sle i32 %1, %4
  %6 = load <4 x i32>, ptr %2, align 8, !tbaa !19
  %7 = load i32, ptr %3, align 4, !tbaa !19
  %8 = icmp sle <4 x i32> %5, %6
  %9 = freeze <4 x i1> %8
  %10 = bitcast <4 x i1> %9 to i4
  %11 = icmp eq i4 %10, -1
  %op.rdx = select i1 %11, i1 %cmp3.not, i1 false
  %add = select i1 %op.rdx, i32 47, i32 7
  %add5 = add i32 %add, %1
  %add7 = add nsw i32 %add5, %7
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #5
  ret i32 %add7
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare range(i32 -1, 2) i32 @llvm.scmp.i32.i32(i32, i32) #4

attributes #0 = { noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #5 = { nounwind }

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
!9 = distinct !{!9, !10}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!7, !7, i64 0}
!12 = distinct !{!12, !10, !13, !14}
!13 = !{!"llvm.loop.isvectorized", i32 1}
!14 = !{!"llvm.loop.unroll.runtime.disable"}
!15 = !{!"branch_weights", i32 4, i32 28}
!16 = distinct !{!16, !10, !13, !14}
!17 = distinct !{!17, !10}
!18 = distinct !{!18, !10, !14, !13}
!19 = !{!6, !6, i64 0}
