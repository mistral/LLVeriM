; ModuleID = 'src/struct_abi.c'
source_filename = "src/struct_abi.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Big = type { [5 x i64] }

@.str = private unnamed_addr constant [20 x i8] c"%d %d %d %lld %lld\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %b = alloca %struct.Big, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #6
  call fastcc void @mk_big(ptr dead_on_unwind writable sret(%struct.Big) align 8 %b)
  %arrayidx = getelementptr inbounds nuw i8, ptr %b, i64 32
  store i64 1, ptr %arrayidx, align 8, !tbaa !9
  %arrayidx4 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %0 = load i64, ptr %arrayidx4, align 8, !tbaa !9
  %call5 = tail call fastcc i64 @sum_big(ptr noundef nonnull byval(%struct.Big) align 8 %b)
  %call6 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 63, i32 noundef 4, i32 noundef 27, i64 noundef %0, i64 noundef %call5)
  %1 = trunc i64 %call5 to i32
  %conv8 = and i32 %1, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #6
  ret i32 %conv8
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define internal fastcc void @mk_big(ptr dead_on_unwind noalias nofree nonnull writable writeonly sret(%struct.Big) align 8 captures(none) initializes((0, 40)) %agg.result) unnamed_addr #2 {
entry:
  store i64 3, ptr %agg.result, align 8, !tbaa !9
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %agg.result, i64 8
  store i64 768, ptr %arrayidx.1, align 8, !tbaa !9
  %arrayidx.2 = getelementptr inbounds nuw i8, ptr %agg.result, i64 16
  store i64 196608, ptr %arrayidx.2, align 8, !tbaa !9
  %arrayidx.3 = getelementptr inbounds nuw i8, ptr %agg.result, i64 24
  store i64 50331648, ptr %arrayidx.3, align 8, !tbaa !9
  %arrayidx.4 = getelementptr inbounds nuw i8, ptr %agg.result, i64 32
  store i64 12884901888, ptr %arrayidx.4, align 8, !tbaa !9
  ret void
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define internal fastcc i64 @sum_big(ptr nofree noundef readonly byval(%struct.Big) align 8 captures(none) %b) unnamed_addr #4 {
entry:
  %0 = load <4 x i64>, ptr %b, align 8, !tbaa !9
  %arrayidx.4 = getelementptr inbounds nuw i8, ptr %b, i64 32
  %1 = load i64, ptr %arrayidx.4, align 8, !tbaa !9
  %2 = tail call i64 @llvm.vector.reduce.add.v4i64(<4 x i64> %0)
  %op.rdx = add i64 %2, %1
  ret i64 %op.rdx
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.vector.reduce.add.v4i64(<4 x i64>) #5

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #6 = { nounwind }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"long long", !7, i64 0}
