; ModuleID = 'src/cxx_sret.cpp'
source_filename = "src/cxx_sret.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress norecurse uwtable
define dso_local noundef range(i32 0, 128) i32 @main() local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  %call.i.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #5, !noalias !9
  br label %for.body.i.i

for.body.i.i:                                     ; preds = %for.body.i.i, %entry
  %indvars.iv.i.i = phi i64 [ 0, %entry ], [ %indvars.iv.next.i.i, %for.body.i.i ]
  %0 = mul nuw nsw i64 %indvars.iv.i.i, %indvars.iv.i.i
  %arrayidx.i.i = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i.i
  %1 = trunc nuw i64 %0 to i32
  store i32 %1, ptr %arrayidx.i.i, align 4, !tbaa !12, !noalias !9
  %indvars.iv.next.i.i = add nuw nsw i64 %indvars.iv.i.i, 1
  %exitcond.not.i.i = icmp eq i64 %indvars.iv.next.i.i, 6
  br i1 %exitcond.not.i.i, label %_ZL4makei.exit, label %for.body.i.i, !llvm.loop !13

_ZL4makei.exit:                                   ; preds = %for.body.i.i
  store i32 100, ptr %call.i.i, align 4, !tbaa !12, !noalias !9
  %call.i15 = invoke noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #5
          to label %for.body.i.preheader unwind label %lpad

for.body.i.preheader:                             ; preds = %_ZL4makei.exit
  tail call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(24) %call.i15, ptr noundef nonnull align 4 dereferenceable(24) %call.i.i, i64 24, i1 false), !tbaa !12
  br label %for.body.i19

for.body.i19:                                     ; preds = %for.body.i.preheader, %for.body.i19
  %indvars.iv.i20 = phi i64 [ %indvars.iv.next.i22, %for.body.i19 ], [ 0, %for.body.i.preheader ]
  %arrayidx.i21 = getelementptr inbounds nuw [4 x i8], ptr %call.i15, i64 %indvars.iv.i20
  %2 = load i32, ptr %arrayidx.i21, align 4, !tbaa !12, !noalias !16
  %mul.i = shl nsw i32 %2, 1
  store i32 %mul.i, ptr %arrayidx.i21, align 4, !tbaa !12, !noalias !16
  %indvars.iv.next.i22 = add nuw nsw i64 %indvars.iv.i20, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next.i22, 6
  br i1 %exitcond.not, label %for.body.i28, label %for.body.i19, !llvm.loop !19

for.body.i28:                                     ; preds = %for.body.i19, %for.body.i28
  %indvars.iv.i29 = phi i64 [ %indvars.iv.next.i31, %for.body.i28 ], [ 0, %for.body.i19 ]
  %s.06.i = phi i32 [ %add.i, %for.body.i28 ], [ 0, %for.body.i19 ]
  %arrayidx.i30 = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i29
  %3 = load i32, ptr %arrayidx.i30, align 4, !tbaa !12
  %add.i = add nsw i32 %3, %s.06.i
  %indvars.iv.next.i31 = add nuw nsw i64 %indvars.iv.i29, 1
  %exitcond.not.i32 = icmp eq i64 %indvars.iv.next.i31, 6
  br i1 %exitcond.not.i32, label %for.body.i38, label %for.body.i28, !llvm.loop !20

for.body.i38:                                     ; preds = %for.body.i28, %for.body.i38
  %indvars.iv.i39 = phi i64 [ %indvars.iv.next.i43, %for.body.i38 ], [ 0, %for.body.i28 ]
  %s.06.i40 = phi i32 [ %add.i42, %for.body.i38 ], [ 0, %for.body.i28 ]
  %arrayidx.i41 = getelementptr inbounds nuw [4 x i8], ptr %call.i15, i64 %indvars.iv.i39
  %4 = load i32, ptr %arrayidx.i41, align 4, !tbaa !12
  %add.i42 = add nsw i32 %4, %s.06.i40
  %indvars.iv.next.i43 = add nuw nsw i64 %indvars.iv.i39, 1
  %exitcond.not.i44 = icmp eq i64 %indvars.iv.next.i43, 6
  br i1 %exitcond.not.i44, label %_ZNK3Buf3sumEv.exit45, label %for.body.i38, !llvm.loop !20

_ZNK3Buf3sumEv.exit45:                            ; preds = %for.body.i38
  %call9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add.i, i32 noundef %add.i42, i32 noundef 0, i32 noundef 6)
  br label %for.body.i51

for.body.i51:                                     ; preds = %for.body.i51, %_ZNK3Buf3sumEv.exit45
  %indvars.iv.i52 = phi i64 [ 0, %_ZNK3Buf3sumEv.exit45 ], [ %indvars.iv.next.i56, %for.body.i51 ]
  %s.06.i53 = phi i32 [ 0, %_ZNK3Buf3sumEv.exit45 ], [ %add.i55, %for.body.i51 ]
  %arrayidx.i54 = getelementptr inbounds nuw [4 x i8], ptr %call.i.i, i64 %indvars.iv.i52
  %5 = load i32, ptr %arrayidx.i54, align 4, !tbaa !12
  %add.i55 = add nsw i32 %5, %s.06.i53
  %indvars.iv.next.i56 = add nuw nsw i64 %indvars.iv.i52, 1
  %exitcond.not.i57 = icmp eq i64 %indvars.iv.next.i56, 6
  br i1 %exitcond.not.i57, label %_ZNK3Buf3sumEv.exit58, label %for.body.i51, !llvm.loop !20

_ZNK3Buf3sumEv.exit58:                            ; preds = %for.body.i51
  %and = and i32 %add.i55, 127
  tail call void @_ZdaPv(ptr noundef %call.i15) #6
  tail call void @_ZdaPv(ptr noundef %call.i.i) #6
  ret i32 %and

lpad:                                             ; preds = %_ZL4makei.exit
  %6 = landingpad { ptr, i32 }
          cleanup
  tail call void @_ZdaPv(ptr noundef %call.i.i) #6
  resume { ptr, i32 } %6
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znam(i64 noundef) local_unnamed_addr #2

; Function Attrs: nobuiltin nounwind
declare void @_ZdaPv(ptr noundef) local_unnamed_addr #3

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #4

attributes #0 = { mustprogress norecurse uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nobuiltin allocsize(0) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nobuiltin nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { builtin allocsize(0) }
attributes #6 = { builtin nounwind }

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
!9 = !{!10}
!10 = distinct !{!10, !11, !"_ZL4makei: %agg.result"}
!11 = distinct !{!11, !"_ZL4makei"}
!12 = !{!6, !6, i64 0}
!13 = distinct !{!13, !14, !15}
!14 = !{!"llvm.loop.mustprogress"}
!15 = !{!"llvm.loop.unroll.disable"}
!16 = !{!17}
!17 = distinct !{!17, !18, !"_ZL5twice3Buf: %agg.result"}
!18 = distinct !{!18, !"_ZL5twice3Buf"}
!19 = distinct !{!19, !14, !15}
!20 = distinct !{!20, !14, !15}
