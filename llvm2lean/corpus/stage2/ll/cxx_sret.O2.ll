; ModuleID = 'src/cxx_sret.cpp'
source_filename = "src/cxx_sret.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress norecurse uwtable
define dso_local noundef range(i32 0, 128) i32 @main() local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  %call.i.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #6, !noalias !9
  %arrayidx.i.4.i = getelementptr inbounds nuw i8, ptr %call.i.i, i64 16
  store i32 16, ptr %arrayidx.i.4.i, align 4, !tbaa !12, !noalias !9
  %arrayidx.i.5.i = getelementptr inbounds nuw i8, ptr %call.i.i, i64 20
  store i32 25, ptr %arrayidx.i.5.i, align 4, !tbaa !12, !noalias !9
  store <4 x i32> <i32 100, i32 1, i32 4, i32 9>, ptr %call.i.i, align 4, !tbaa !12, !noalias !9
  %call.i15 = invoke noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #6
          to label %for.body.i.preheader unwind label %_ZN3BufD2Ev.exit73

for.body.i.preheader:                             ; preds = %entry
  tail call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(24) %call.i15, ptr noundef nonnull align 4 dereferenceable(24) %call.i.i, i64 24, i1 false), !tbaa !12
  %0 = load <4 x i32>, ptr %call.i15, align 4, !tbaa !12, !noalias !13
  %arrayidx.i20.4 = getelementptr inbounds nuw i8, ptr %call.i15, i64 16
  %1 = load i32, ptr %arrayidx.i20.4, align 4, !tbaa !12, !noalias !13
  %arrayidx.i20.5 = getelementptr inbounds nuw i8, ptr %call.i15, i64 20
  %2 = load i32, ptr %arrayidx.i20.5, align 4, !tbaa !12, !noalias !13
  %3 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %0)
  %op.rdx = add i32 %3, %1
  %op.rdx94 = add i32 %op.rdx, %2
  %add.i41.5 = shl i32 %op.rdx94, 1
  %call9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 155, i32 noundef %add.i41.5, i32 noundef 0, i32 noundef 6)
  %4 = load <4 x i32>, ptr %call.i.i, align 4, !tbaa !12
  %5 = load i32, ptr %arrayidx.i.4.i, align 4, !tbaa !12
  %6 = load i32, ptr %arrayidx.i.5.i, align 4, !tbaa !12
  %7 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %4)
  %op.rdx95 = add i32 %7, %5
  %op.rdx96 = add i32 %op.rdx95, %6
  %and = and i32 %op.rdx96, 127
  tail call void @_ZdaPv(ptr noundef nonnull %call.i15) #7
  tail call void @_ZdaPv(ptr noundef nonnull %call.i.i) #7
  ret i32 %and

_ZN3BufD2Ev.exit73:                               ; preds = %entry
  %8 = landingpad { ptr, i32 }
          cleanup
  tail call void @_ZdaPv(ptr noundef nonnull %call.i.i) #7
  resume { ptr, i32 } %8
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

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #5

attributes #0 = { mustprogress norecurse uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nobuiltin allocsize(0) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nobuiltin nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #6 = { builtin allocsize(0) }
attributes #7 = { builtin nounwind }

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
!13 = !{!14}
!14 = distinct !{!14, !15, !"_ZL5twice3Buf: %agg.result"}
!15 = distinct !{!15, !"_ZL5twice3Buf"}
