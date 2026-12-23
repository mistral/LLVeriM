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
  br label %for.cond2.preheader

for.cond2.preheader:                              ; preds = %for.cond2.preheader.lr.ph, %for.cond.cleanup7
  %i.060 = phi i64 [ 1, %for.cond2.preheader.lr.ph ], [ %inc28, %for.cond.cleanup7 ]
  br label %land.rhs

for.cond.cleanup:                                 ; preds = %for.cond.cleanup7, %entry
  ret void

for.cond2.loopexit:                               ; preds = %for.body12, %for.cond9.preheader
  %cmp3.not = icmp eq i64 %sub, 0
  br i1 %cmp3.not, label %for.cond.cleanup7, label %land.rhs, !llvm.loop !9

land.rhs:                                         ; preds = %for.cond2.preheader, %for.cond2.loopexit
  %j.058 = phi i64 [ %sub, %for.cond2.loopexit ], [ %i.060, %for.cond2.preheader ]
  %sub = add i64 %j.058, -1
  %mul = mul i64 %sub, %sz
  %add.ptr = getelementptr inbounds nuw i8, ptr %base, i64 %mul
  %mul4 = mul i64 %j.058, %sz
  %add.ptr5 = getelementptr inbounds nuw i8, ptr %base, i64 %mul4
  %call = tail call i32 %cmp(ptr noundef %add.ptr, ptr noundef %add.ptr5) #5
  %cmp6 = icmp sgt i32 %call, 0
  br i1 %cmp6, label %for.cond9.preheader, label %for.cond.cleanup7

for.cond9.preheader:                              ; preds = %land.rhs
  br i1 %cmp1055.not, label %for.cond2.loopexit, label %for.body12

for.cond.cleanup7:                                ; preds = %land.rhs, %for.cond2.loopexit
  %inc28 = add nuw i64 %i.060, 1
  %exitcond65.not = icmp eq i64 %inc28, %n
  br i1 %exitcond65.not, label %for.cond.cleanup, label %for.cond2.preheader, !llvm.loop !12

for.body12:                                       ; preds = %for.cond9.preheader, %for.body12
  %k.056 = phi i64 [ %inc, %for.body12 ], [ 0, %for.cond9.preheader ]
  %arrayidx = getelementptr i8, ptr %add.ptr, i64 %k.056
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !13
  %arrayidx17 = getelementptr i8, ptr %add.ptr5, i64 %k.056
  %1 = load i8, ptr %arrayidx17, align 1, !tbaa !13
  store i8 %1, ptr %arrayidx, align 1, !tbaa !13
  store i8 %0, ptr %arrayidx17, align 1, !tbaa !13
  %inc = add nuw i64 %k.056, 1
  %exitcond.not = icmp eq i64 %inc, %sz
  br i1 %exitcond.not, label %for.cond2.loopexit, label %for.body12, !llvm.loop !14
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local range(i32 -1, 2) i32 @cmp_int(ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) #2 {
entry:
  %0 = load i32, ptr %a, align 4, !tbaa !15
  %1 = load i32, ptr %b, align 4, !tbaa !15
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
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  %mul = mul nuw nsw i32 %and, 40
  %0 = load i32, ptr %a, align 16, !tbaa !15
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %a, i64 20
  %1 = load i32, ptr %arrayidx6, align 4, !tbaa !15
  %add = or disjoint i32 %mul, 7
  %add5 = add i32 %add, %0
  %add7 = add nsw i32 %add5, %1
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #5
  ret i32 %add7

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 1, %entry ], [ %indvars.iv.next, %for.body ]
  %ok.012 = phi i32 [ 1, %entry ], [ %and, %for.body ]
  %2 = getelementptr [4 x i8], ptr %a, i64 %indvars.iv
  %arrayidx = getelementptr i8, ptr %2, i64 -4
  %3 = load i32, ptr %arrayidx, align 4, !tbaa !15
  %4 = load i32, ptr %2, align 4, !tbaa !15
  %cmp3.not = icmp sgt i32 %3, %4
  %and = select i1 %cmp3.not, i32 0, i32 %ok.012
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 6
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !16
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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = distinct !{!12, !10, !11}
!13 = !{!7, !7, i64 0}
!14 = distinct !{!14, !10, !11}
!15 = !{!6, !6, i64 0}
!16 = distinct !{!16, !10, !11}
