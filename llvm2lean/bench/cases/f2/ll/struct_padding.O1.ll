; ModuleID = 'src/struct_padding.c'
source_filename = "src/struct_padding.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i8, i32 }

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local range(i32 0, 2) i32 @same(ptr nofree noundef readonly captures(none) %x, ptr nofree noundef readonly captures(none) %y) local_unnamed_addr #0 {
entry:
  %0 = load i64, ptr %x, align 1
  %1 = load i64, ptr %y, align 1
  %2 = icmp ne i64 %0, %1
  %3 = zext i1 %2 to i32
  %cmp = icmp eq i32 %3, 0
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local range(i32 0, 4) i32 @main() local_unnamed_addr #1 {
entry:
  %z1 = alloca %struct.S, align 8
  %z2 = alloca %struct.S, align 8
  %u1 = alloca %struct.S, align 4
  %u2 = alloca %struct.S, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %z1) #3
  call void @llvm.lifetime.start.p0(ptr nonnull %z2) #3
  call void @llvm.lifetime.start.p0(ptr nonnull %u1) #3
  call void @llvm.lifetime.start.p0(ptr nonnull %u2) #3
  store i64 0, ptr %z1, align 8
  store i64 0, ptr %z2, align 8
  store i8 7, ptr %z1, align 8, !tbaa !9
  %i = getelementptr inbounds nuw i8, ptr %z1, i64 4
  store i32 9, ptr %i, align 4, !tbaa !11
  store i8 7, ptr %z2, align 8, !tbaa !9
  %i2 = getelementptr inbounds nuw i8, ptr %z2, i64 4
  store i32 9, ptr %i2, align 4, !tbaa !11
  store i8 7, ptr %u1, align 4, !tbaa !9
  %i4 = getelementptr inbounds nuw i8, ptr %u1, i64 4
  store i32 9, ptr %i4, align 4, !tbaa !11
  store i8 7, ptr %u2, align 4, !tbaa !9
  %i6 = getelementptr inbounds nuw i8, ptr %u2, i64 4
  store i32 9, ptr %i6, align 4, !tbaa !11
  %call = call i32 @same(ptr noundef nonnull %z1, ptr noundef nonnull %z2)
  %call7 = call i32 @same(ptr noundef nonnull %u1, ptr noundef nonnull %u2)
  %mul = shl nuw nsw i32 %call7, 1
  %add = or disjoint i32 %mul, %call
  call void @llvm.lifetime.end.p0(ptr nonnull %u2) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %u1) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %z2) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %z1) #3
  ret i32 %add
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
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
!9 = !{!10, !7, i64 0}
!10 = !{!"S", !7, i64 0, !6, i64 4}
!11 = !{!10, !6, i64 4}
