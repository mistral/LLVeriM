; ModuleID = 'src/checked_mul_u.c'
source_filename = "src/checked_mul_u.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [25 x i8] c"%d %d %d %d %d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define dso_local range(i32 0, 2) i32 @checked_mul(i32 noundef %a, i32 noundef %b, ptr nofree noundef writeonly captures(none) initializes((0, 4)) %out) local_unnamed_addr #0 {
entry:
  %0 = tail call { i32, i1 } @llvm.umul.with.overflow.i32(i32 %a, i32 %b)
  %1 = extractvalue { i32, i1 } %0, 1
  %2 = extractvalue { i32, i1 } %0, 0
  %conv = zext i1 %1 to i32
  store i32 %2, ptr %out, align 4, !tbaa !9
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 16) i32 @main() local_unnamed_addr #3 {
entry:
  %r1 = alloca i32, align 4
  %r2 = alloca i32, align 4
  %r3 = alloca i32, align 4
  %r4 = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %r1) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r2) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r3) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r4) #5
  %call = call i32 @checked_mul(i32 noundef 1000, i32 noundef 1000, ptr noundef nonnull %r1)
  %call1 = call i32 @checked_mul(i32 noundef 46341, i32 noundef 46341, ptr noundef nonnull %r2)
  %call2 = call i32 @checked_mul(i32 noundef -2147483648, i32 noundef -1, ptr noundef nonnull %r3)
  %call3 = call i32 @checked_mul(i32 noundef -46340, i32 noundef 46341, ptr noundef nonnull %r4)
  %0 = load i32, ptr %r1, align 4, !tbaa !9
  %1 = load i32, ptr %r2, align 4, !tbaa !9
  %2 = load i32, ptr %r3, align 4, !tbaa !9
  %3 = load i32, ptr %r4, align 4, !tbaa !9
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %0, i32 noundef %call1, i32 noundef %1, i32 noundef %call2, i32 noundef %2, i32 noundef %call3, i32 noundef %3)
  %mul = shl nuw nsw i32 %call1, 1
  %mul5 = shl nuw nsw i32 %call2, 2
  %4 = or disjoint i32 %mul5, %mul
  %mul7 = shl nuw nsw i32 %call3, 3
  %5 = or disjoint i32 %4, %mul7
  %add8 = or disjoint i32 %5, %call
  call void @llvm.lifetime.end.p0(ptr nonnull %r4) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r3) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r2) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r1) #5
  ret i32 %add8
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #3 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = !{!6, !6, i64 0}
