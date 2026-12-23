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
  %0 = load <2 x i64>, ptr %b, align 8, !tbaa !9
  store <2 x i64> %0, ptr %agg.result, align 8, !tbaa !9
  %c2 = getelementptr inbounds nuw i8, ptr %agg.result, i64 16
  %1 = load i64, ptr %p, align 8, !tbaa !11
  store i64 %1, ptr %c2, align 8, !tbaa !13
  ret void
}

; Function Attrs: mustprogress norecurse nounwind uwtable
define dso_local noundef range(i32 -2147483621, -2147483648) i32 @main() local_unnamed_addr #1 {
for.body.lr.ph.i:
  %p = alloca %struct.Pod, align 8
  %agg.tmp1 = alloca %struct.Pod, align 8
  %call.i.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #8, !noalias !14
  %arrayidx.i.4.i = getelementptr inbounds nuw i8, ptr %call.i.i, i64 16
  store i32 16, ptr %arrayidx.i.4.i, align 4, !tbaa !17, !noalias !14
  %arrayidx.i.5.i = getelementptr inbounds nuw i8, ptr %call.i.i, i64 20
  store i32 25, ptr %arrayidx.i.5.i, align 4, !tbaa !17, !noalias !14
  store <4 x i32> <i32 100, i32 1, i32 4, i32 9>, ptr %call.i.i, align 4, !tbaa !17, !noalias !14
  %call.i = tail call noalias noundef nonnull dereferenceable(24) ptr @_Znam(i64 noundef 24) #8
  %0 = load i32, ptr @_ZL6copies, align 4, !tbaa !17
  %inc.i = add nsw i32 %0, 1
  store i32 %inc.i, ptr @_ZL6copies, align 4, !tbaa !17
  tail call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(24) %call.i, ptr noundef nonnull align 4 dereferenceable(24) %call.i.i, i64 24, i1 false), !tbaa !17
  %1 = load <4 x i32>, ptr %call.i, align 4, !tbaa !17, !noalias !18
  %arrayidx.i18.4 = getelementptr inbounds nuw i8, ptr %call.i, i64 16
  %2 = load i32, ptr %arrayidx.i18.4, align 4, !tbaa !17, !noalias !18
  %arrayidx.i18.5 = getelementptr inbounds nuw i8, ptr %call.i, i64 20
  %3 = load i32, ptr %arrayidx.i18.5, align 4, !tbaa !17, !noalias !18
  call void @llvm.lifetime.start.p0(ptr nonnull %p) #9
  store i64 1, ptr %agg.tmp1, align 8, !tbaa !11
  %b = getelementptr inbounds nuw i8, ptr %agg.tmp1, i64 8
  store i64 2, ptr %b, align 8, !tbaa !21
  %c3 = getelementptr inbounds nuw i8, ptr %agg.tmp1, i64 16
  store i64 3, ptr %c3, align 8, !tbaa !13
  call void @_Z6rotate3Pod(ptr dead_on_unwind nonnull writable sret(%struct.Pod) align 8 %p, ptr noundef nonnull byval(%struct.Pod) align 8 %agg.tmp1)
  %4 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %1)
  %op.rdx = add i32 %4, %2
  %op.rdx87 = add i32 %op.rdx, %3
  %add.i39.5 = shl i32 %op.rdx87, 1
  %5 = load i64, ptr %p, align 8, !tbaa !11
  %mul = mul nsw i64 %5, 100
  %b7 = getelementptr inbounds nuw i8, ptr %p, i64 8
  %6 = load i64, ptr %b7, align 8, !tbaa !21
  %mul8 = mul nsw i64 %6, 10
  %add = add nsw i64 %mul8, %mul
  %c9 = getelementptr inbounds nuw i8, ptr %p, i64 16
  %7 = load i64, ptr %c9, align 8, !tbaa !13
  %add10 = add nsw i64 %add, %7
  %call11 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 155, i32 noundef %add.i39.5, i32 noundef 0, i32 noundef 6, i32 noundef %inc.i, i64 noundef %add10)
  %8 = load i32, ptr @_ZL6copies, align 4, !tbaa !17
  %add13 = add nsw i32 %8, 27
  call void @llvm.lifetime.end.p0(ptr nonnull %p) #9
  tail call void @_ZdaPv(ptr noundef nonnull %call.i) #10
  tail call void @_ZdaPv(ptr noundef nonnull %call.i.i) #10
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

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #7

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nobuiltin allocsize(0) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nobuiltin nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #7 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #8 = { builtin nounwind allocsize(0) }
attributes #9 = { nounwind }
attributes #10 = { builtin nounwind }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"long", !7, i64 0}
!11 = !{!12, !10, i64 0}
!12 = !{!"_ZTS3Pod", !10, i64 0, !10, i64 8, !10, i64 16}
!13 = !{!12, !10, i64 16}
!14 = !{!15}
!15 = distinct !{!15, !16, !"_ZL4makei: %agg.result"}
!16 = distinct !{!16, !"_ZL4makei"}
!17 = !{!6, !6, i64 0}
!18 = !{!19}
!19 = distinct !{!19, !20, !"_ZL5twice3Buf: %agg.result"}
!20 = distinct !{!20, !"_ZL5twice3Buf"}
!21 = !{!12, !10, i64 8}
