; ModuleID = 'src/cpp_byvalue.cpp'
source_filename = "src/cpp_byvalue.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Pod = type { i64, i64, i64 }

@.str = private unnamed_addr constant [20 x i8] c"%d %d %d %d %d %ld\0A\00", align 1
@_ZL6copies = internal unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @_Z6rotate3Pod(ptr dead_on_unwind noalias nofree writable writeonly sret(%struct.Pod) align 8 captures(none) initializes((0, 24)) %agg.result, ptr nofree noundef readonly byval(%struct.Pod) align 8 captures(none) %p) local_unnamed_addr #0 {
entry:
  %b = getelementptr inbounds nuw i8, ptr %p, i64 8
  %0 = load i64, ptr %b, align 8, !tbaa !9
  store i64 %0, ptr %agg.result, align 8, !tbaa !12
  %b1 = getelementptr inbounds nuw i8, ptr %agg.result, i64 8
  %c = getelementptr inbounds nuw i8, ptr %p, i64 16
  %1 = load i64, ptr %c, align 8, !tbaa !13
  store i64 %1, ptr %b1, align 8, !tbaa !9
  %c2 = getelementptr inbounds nuw i8, ptr %agg.result, i64 16
  %2 = load i64, ptr %p, align 8, !tbaa !12
  store i64 %2, ptr %c2, align 8, !tbaa !13
  ret void
}

; Function Attrs: mustprogress norecurse nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #1 {
entry:
  %p = alloca %struct.Pod, align 8
  %agg.tmp1 = alloca %struct.Pod, align 8
  %call.i.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #7, !noalias !14
  br label %for.body.i.i

for.body.i.i:                                     ; preds = %for.body.i.i, %entry
  %indvars.iv.i.i = phi i64 [ %indvars.iv.next.i.i, %for.body.i.i ], [ 0, %entry ]
  %0 = mul nuw nsw i64 %indvars.iv.i.i, %indvars.iv.i.i
  %arrayidx.i.i = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i.i
  %1 = trunc nuw i64 %0 to i32
  store i32 %1, ptr %arrayidx.i.i, align 4, !tbaa !17, !noalias !14
  %indvars.iv.next.i.i = add nuw nsw i64 %indvars.iv.i.i, 1
  %exitcond.not.i.i = icmp eq i64 %indvars.iv.next.i.i, 6
  br i1 %exitcond.not.i.i, label %for.body.lr.ph.i, label %for.body.i.i, !llvm.loop !18

for.body.lr.ph.i:                                 ; preds = %for.body.i.i
  store i32 100, ptr %call.i.i, align 4, !tbaa !17, !noalias !14
  %call.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #7
  %2 = load i32, ptr @_ZL6copies, align 4, !tbaa !17
  %inc.i = add nsw i32 %2, 1
  store i32 %inc.i, ptr @_ZL6copies, align 4, !tbaa !17
  tail call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(24) %call.i, ptr noundef nonnull align 4 dereferenceable(24) %call.i.i, i64 24, i1 false), !tbaa !17
  br label %for.body.i16

for.body.i16:                                     ; preds = %for.body.lr.ph.i, %for.body.i16
  %indvars.iv.i17 = phi i64 [ %indvars.iv.next.i19, %for.body.i16 ], [ 0, %for.body.lr.ph.i ]
  %arrayidx.i18 = getelementptr inbounds nuw [4 x i8], ptr %call.i, i64 %indvars.iv.i17
  %3 = load i32, ptr %arrayidx.i18, align 4, !tbaa !17, !noalias !21
  %mul.i = shl nsw i32 %3, 1
  store i32 %mul.i, ptr %arrayidx.i18, align 4, !tbaa !17, !noalias !21
  %indvars.iv.next.i19 = add nuw nsw i64 %indvars.iv.i17, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next.i19, 6
  br i1 %exitcond.not, label %for.body.lr.ph.i22, label %for.body.i16, !llvm.loop !24

for.body.lr.ph.i22:                               ; preds = %for.body.i16
  call void @llvm.lifetime.start.p0(ptr nonnull %p) #8
  store i64 1, ptr %agg.tmp1, align 8, !tbaa !12
  %b = getelementptr inbounds nuw i8, ptr %agg.tmp1, i64 8
  store i64 2, ptr %b, align 8, !tbaa !9
  %c3 = getelementptr inbounds nuw i8, ptr %agg.tmp1, i64 16
  store i64 3, ptr %c3, align 8, !tbaa !13
  call void @_Z6rotate3Pod(ptr dead_on_unwind nonnull writable sret(%struct.Pod) align 8 %p, ptr noundef nonnull byval(%struct.Pod) align 8 %agg.tmp1)
  br label %for.body.i25

for.body.i25:                                     ; preds = %for.body.i25, %for.body.lr.ph.i22
  %indvars.iv.i26 = phi i64 [ 0, %for.body.lr.ph.i22 ], [ %indvars.iv.next.i28, %for.body.i25 ]
  %s.06.i = phi i32 [ 0, %for.body.lr.ph.i22 ], [ %add.i, %for.body.i25 ]
  %arrayidx.i27 = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i26
  %4 = load i32, ptr %arrayidx.i27, align 4, !tbaa !17
  %add.i = add nsw i32 %4, %s.06.i
  %indvars.iv.next.i28 = add nuw nsw i64 %indvars.iv.i26, 1
  %exitcond.not.i29 = icmp eq i64 %indvars.iv.next.i28, 6
  br i1 %exitcond.not.i29, label %for.body.i35, label %for.body.i25, !llvm.loop !25

for.body.i35:                                     ; preds = %for.body.i25, %for.body.i35
  %indvars.iv.i36 = phi i64 [ %indvars.iv.next.i40, %for.body.i35 ], [ 0, %for.body.i25 ]
  %s.06.i37 = phi i32 [ %add.i39, %for.body.i35 ], [ 0, %for.body.i25 ]
  %arrayidx.i38 = getelementptr inbounds nuw [4 x i8], ptr %call.i, i64 %indvars.iv.i36
  %5 = load i32, ptr %arrayidx.i38, align 4, !tbaa !17
  %add.i39 = add nsw i32 %5, %s.06.i37
  %indvars.iv.next.i40 = add nuw nsw i64 %indvars.iv.i36, 1
  %exitcond.not.i41 = icmp eq i64 %indvars.iv.next.i40, 6
  br i1 %exitcond.not.i41, label %for.body.lr.ph.i45, label %for.body.i35, !llvm.loop !25

for.body.lr.ph.i45:                               ; preds = %for.body.i35
  %6 = load i64, ptr %p, align 8, !tbaa !12
  %mul = mul nsw i64 %6, 100
  %b7 = getelementptr inbounds nuw i8, ptr %p, i64 8
  %7 = load i64, ptr %b7, align 8, !tbaa !9
  %mul8 = mul nsw i64 %7, 10
  %add = add nsw i64 %mul8, %mul
  %c9 = getelementptr inbounds nuw i8, ptr %p, i64 16
  %8 = load i64, ptr %c9, align 8, !tbaa !13
  %add10 = add nsw i64 %add, %8
  %call11 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add.i, i32 noundef %add.i39, i32 noundef 0, i32 noundef 6, i32 noundef %inc.i, i64 noundef %add10)
  br label %for.body.i48

for.body.i48:                                     ; preds = %for.body.i48, %for.body.lr.ph.i45
  %indvars.iv.i49 = phi i64 [ 0, %for.body.lr.ph.i45 ], [ %indvars.iv.next.i53, %for.body.i48 ]
  %s.06.i50 = phi i32 [ 0, %for.body.lr.ph.i45 ], [ %add.i52, %for.body.i48 ]
  %arrayidx.i51 = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i49
  %9 = load i32, ptr %arrayidx.i51, align 4, !tbaa !17
  %add.i52 = add nsw i32 %9, %s.06.i50
  %indvars.iv.next.i53 = add nuw nsw i64 %indvars.iv.i49, 1
  %exitcond.not.i54 = icmp eq i64 %indvars.iv.next.i53, 6
  br i1 %exitcond.not.i54, label %_ZN3BufD2Ev.exit67, label %for.body.i48, !llvm.loop !25

_ZN3BufD2Ev.exit67:                               ; preds = %for.body.i48
  %and = and i32 %add.i52, 127
  %10 = load i32, ptr @_ZL6copies, align 4, !tbaa !17
  %add13 = add nsw i32 %10, %and
  call void @llvm.lifetime.end.p0(ptr nonnull %p) #8
  tail call void @_ZdaPv(ptr noundef nonnull %call.i) #9
  tail call void @_ZdaPv(ptr noundef nonnull %call.i.i) #9
  ret i32 %add13
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znam(i64 noundef) local_unnamed_addr #4

; Function Attrs: nobuiltin nounwind
declare void @_ZdaPv(ptr noundef) local_unnamed_addr #5

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #6

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nobuiltin allocsize(0) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nobuiltin nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #7 = { builtin nounwind allocsize(0) }
attributes #8 = { nounwind }
attributes #9 = { builtin nounwind }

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
!8 = !{!"Simple C++ TBAA"}
!9 = !{!10, !11, i64 8}
!10 = !{!"_ZTS3Pod", !11, i64 0, !11, i64 8, !11, i64 16}
!11 = !{!"long", !7, i64 0}
!12 = !{!10, !11, i64 0}
!13 = !{!10, !11, i64 16}
!14 = !{!15}
!15 = distinct !{!15, !16, !"_ZL4makei: %agg.result"}
!16 = distinct !{!16, !"_ZL4makei"}
!17 = !{!6, !6, i64 0}
!18 = distinct !{!18, !19, !20}
!19 = !{!"llvm.loop.mustprogress"}
!20 = !{!"llvm.loop.unroll.disable"}
!21 = !{!22}
!22 = distinct !{!22, !23, !"_ZL5twice3Buf: %agg.result"}
!23 = distinct !{!23, !"_ZL5twice3Buf"}
!24 = distinct !{!24, !19, !20}
!25 = distinct !{!25, !19, !20}
