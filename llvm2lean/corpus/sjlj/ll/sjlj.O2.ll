; ModuleID = 'src/sjlj.c'
source_filename = "src/sjlj.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__jmp_buf_tag = type { [8 x i64], i32, %struct.__sigset_t }
%struct.__sigset_t = type { [16 x i64] }

@b = internal global [1 x %struct.__jmp_buf_tag] zeroinitializer, align 16
@.str = private unnamed_addr constant [8 x i8] c"run=%d\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local i32 @run(i32 noundef %0) local_unnamed_addr #0 {
  %2 = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %2)
  store volatile i32 0, ptr %2, align 4, !tbaa !9
  %3 = call i32 @_setjmp(ptr noundef nonnull @b) #7
  %4 = icmp eq i32 %3, 0
  br i1 %4, label %5, label %12

5:                                                ; preds = %1
  %6 = icmp sgt i32 %0, 0
  br i1 %6, label %7, label %36

7:                                                ; preds = %5
  %8 = and i32 %0, 3
  %9 = icmp ult i32 %0, 4
  br i1 %9, label %28, label %10

10:                                               ; preds = %7
  %11 = and i32 %0, 2147483644
  br label %14

12:                                               ; preds = %1
  %13 = load volatile i32, ptr %2, align 4, !tbaa !9
  call void @llvm.lifetime.end.p0(ptr nonnull %2)
  ret i32 %13

14:                                               ; preds = %14, %10
  %15 = phi i32 [ 0, %10 ], [ %24, %14 ]
  %16 = load volatile i32, ptr %2, align 4, !tbaa !9
  %17 = add nsw i32 %16, 1
  store volatile i32 %17, ptr %2, align 4, !tbaa !9
  %18 = load volatile i32, ptr %2, align 4, !tbaa !9
  %19 = add nsw i32 %18, 1
  store volatile i32 %19, ptr %2, align 4, !tbaa !9
  %20 = load volatile i32, ptr %2, align 4, !tbaa !9
  %21 = add nsw i32 %20, 1
  store volatile i32 %21, ptr %2, align 4, !tbaa !9
  %22 = load volatile i32, ptr %2, align 4, !tbaa !9
  %23 = add nsw i32 %22, 1
  store volatile i32 %23, ptr %2, align 4, !tbaa !9
  %24 = add i32 %15, 4
  %25 = icmp eq i32 %24, %11
  br i1 %25, label %26, label %14, !llvm.loop !10

26:                                               ; preds = %14
  %27 = icmp eq i32 %8, 0
  br i1 %27, label %36, label %28

28:                                               ; preds = %26, %7
  %29 = icmp ne i32 %8, 0
  call void @llvm.assume(i1 %29)
  br label %30

30:                                               ; preds = %30, %28
  %31 = phi i32 [ 0, %28 ], [ %34, %30 ]
  %32 = load volatile i32, ptr %2, align 4, !tbaa !9
  %33 = add nsw i32 %32, 1
  store volatile i32 %33, ptr %2, align 4, !tbaa !9
  %34 = add i32 %31, 1
  %35 = icmp eq i32 %34, %8
  br i1 %35, label %36, label %30, !llvm.loop !12

36:                                               ; preds = %26, %30, %5
  call fastcc void @jump()
  unreachable
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nounwind returns_twice
declare i32 @_setjmp(ptr noundef) local_unnamed_addr #2

; Function Attrs: noinline noreturn nounwind uwtable
define internal fastcc void @jump() unnamed_addr #3 {
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef 1) #8
  unreachable
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
  %1 = tail call i32 @run(i32 noundef 3)
  %2 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %1)
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: noreturn nounwind
declare void @longjmp(ptr noundef, i32 noundef) local_unnamed_addr #5

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #6

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nounwind returns_twice "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noinline noreturn nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #7 = { nounwind returns_twice }
attributes #8 = { noreturn nounwind }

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
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
!12 = distinct !{!12, !13}
!13 = !{!"llvm.loop.unroll.disable"}
