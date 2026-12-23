; ModuleID = 'src/memcpy_overlap.c'
source_filename = "src/memcpy_overlap.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @shift(ptr nofree noundef writeonly captures(none) %d, ptr nofree noundef readonly captures(none) %s, i64 noundef %n) local_unnamed_addr #0 {
entry:
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 1 %d, ptr align 1 %s, i64 %n, i1 false)
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local range(i32 -4608, 4573) i32 @main() local_unnamed_addr #2 {
entry:
  %buf = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %buf) #3
  store i64 578437695752307201, ptr %buf, align 8
  %add.ptr = getelementptr inbounds nuw i8, ptr %buf, i64 1
  call void @shift(ptr noundef nonnull %add.ptr, ptr noundef nonnull %buf, i64 noundef 6)
  %0 = load i8, ptr %buf, align 8, !tbaa !9
  %conv = sext i8 %0 to i32
  %1 = load i8, ptr %add.ptr, align 1, !tbaa !9
  %conv.1 = sext i8 %1 to i32
  %mul.1 = shl nsw i32 %conv.1, 1
  %add2.1 = add nsw i32 %mul.1, %conv
  %arrayidx.2 = getelementptr inbounds nuw i8, ptr %buf, i64 2
  %2 = load i8, ptr %arrayidx.2, align 2, !tbaa !9
  %conv.2 = sext i8 %2 to i32
  %mul.2 = mul nsw i32 %conv.2, 3
  %add2.2 = add nsw i32 %mul.2, %add2.1
  %arrayidx.3 = getelementptr inbounds nuw i8, ptr %buf, i64 3
  %3 = load i8, ptr %arrayidx.3, align 1, !tbaa !9
  %conv.3 = sext i8 %3 to i32
  %mul.3 = shl nsw i32 %conv.3, 2
  %add2.3 = add nsw i32 %mul.3, %add2.2
  %arrayidx.4 = getelementptr inbounds nuw i8, ptr %buf, i64 4
  %4 = load i8, ptr %arrayidx.4, align 4, !tbaa !9
  %conv.4 = sext i8 %4 to i32
  %mul.4 = mul nsw i32 %conv.4, 5
  %add2.4 = add nsw i32 %mul.4, %add2.3
  %arrayidx.5 = getelementptr inbounds nuw i8, ptr %buf, i64 5
  %5 = load i8, ptr %arrayidx.5, align 1, !tbaa !9
  %conv.5 = sext i8 %5 to i32
  %mul.5 = mul nsw i32 %conv.5, 6
  %add2.5 = add nsw i32 %mul.5, %add2.4
  %arrayidx.6 = getelementptr inbounds nuw i8, ptr %buf, i64 6
  %6 = load i8, ptr %arrayidx.6, align 2, !tbaa !9
  %conv.6 = sext i8 %6 to i32
  %mul.6 = mul nsw i32 %conv.6, 7
  %add2.6 = add nsw i32 %mul.6, %add2.5
  %arrayidx.7 = getelementptr inbounds nuw i8, ptr %buf, i64 7
  %7 = load i8, ptr %arrayidx.7, align 1, !tbaa !9
  %conv.7 = sext i8 %7 to i32
  %mul.7 = shl nsw i32 %conv.7, 3
  %add2.7 = add nsw i32 %mul.7, %add2.6
  call void @llvm.lifetime.end.p0(ptr nonnull %buf) #3
  ret i32 %add2.7
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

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
!9 = !{!7, !7, i64 0}
