; ModuleID = 'llvm-link'
source_filename = "llvm-link"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__jmp_buf_tag = type { [8 x i64], i32, %struct.__sigset_t }
%struct.__sigset_t = type { [16 x i64] }

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@vfirst = dso_local global i32 1, align 4
@vs = dso_local global [8 x i64] zeroinitializer, align 16
@acc = dso_local local_unnamed_addr global i64 0, align 8
@glim = dso_local global i32 0, align 4
@b = dso_local global [1 x %struct.__jmp_buf_tag] zeroinitializer, align 16

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main(i32 noundef %0, ptr noundef %1) #0 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca ptr, align 8
  %6 = alloca i32, align 4
  store i32 0, ptr %3, align 4
  store i32 %0, ptr %4, align 4
  store ptr %1, ptr %5, align 8
  %7 = load ptr, ptr %5, align 8
  %8 = load i32, ptr %4, align 4
  %9 = add nsw i32 %8, 10
  store i32 %9, ptr %6, align 4
  %10 = load i32, ptr %6, align 4
  %11 = add nsw i32 %10, 5
  store i32 %11, ptr @glim, align 4
  %12 = load i32, ptr %6, align 4
  %13 = call i32 @f(i32 noundef %12)
  %14 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %13)
  ret i32 0
}

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: noinline nounwind uwtable
define dso_local range(i32 -2147483647, -2147483648) i32 @f(i32 noundef %0) #2 {
  %2 = load volatile i32, ptr @vfirst, align 4, !tbaa !10
  %3 = load volatile i64, ptr @vs, align 16, !tbaa !11
  %4 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 8), align 8, !tbaa !11
  %5 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 16), align 16, !tbaa !11
  %6 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 24), align 8, !tbaa !11
  %7 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 32), align 16, !tbaa !11
  %8 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 40), align 8, !tbaa !11
  %9 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 48), align 16, !tbaa !11
  %10 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 56), align 8, !tbaa !11
  %11 = icmp eq i32 %2, 0
  %12 = sext i32 %0 to i64
  br i1 %11, label %16, label %13

13:                                               ; preds = %1
  %14 = call i32 @_setjmp(ptr noundef nonnull @b) #7
  %15 = icmp eq i32 %14, 0
  br i1 %15, label %16, label %26

16:                                               ; preds = %13, %1
  call void @g9b(i32 noundef %0, i64 noundef %3, i64 noundef %4, i64 noundef %5, i64 noundef %6, i64 noundef %7, i64 noundef %8, i64 noundef %9, i64 noundef %10) #8
  %17 = add nsw i64 %3, %12
  %18 = xor i64 %4, %12
  %19 = mul nsw i64 %12, 3
  %20 = add nsw i64 %19, %5
  %21 = sub nsw i64 %6, %12
  %22 = add nsw i64 %17, %7
  %23 = add nsw i64 %18, %8
  %24 = add nsw i64 %20, %9
  %25 = add nsw i64 %21, %10
  br label %28

26:                                               ; preds = %13
  %27 = add nsw i32 %0, 1
  ret i32 %27

28:                                               ; preds = %28, %16
  %29 = phi i64 [ %38, %28 ], [ %12, %16 ]
  %30 = phi i64 [ %40, %28 ], [ %17, %16 ]
  %31 = phi i64 [ %41, %28 ], [ %18, %16 ]
  %32 = phi i64 [ %43, %28 ], [ %20, %16 ]
  %33 = phi i64 [ %44, %28 ], [ %21, %16 ]
  %34 = phi i64 [ %45, %28 ], [ %22, %16 ]
  %35 = phi i64 [ %46, %28 ], [ %23, %16 ]
  %36 = phi i64 [ %47, %28 ], [ %24, %16 ]
  %37 = phi i64 [ %48, %28 ], [ %25, %16 ]
  %38 = add nsw i64 %29, 1
  %39 = trunc nsw i64 %38 to i32
  call void @g9b(i32 noundef %39, i64 noundef %30, i64 noundef %31, i64 noundef %32, i64 noundef %33, i64 noundef %34, i64 noundef %35, i64 noundef %36, i64 noundef %37) #8
  %40 = add nsw i64 %30, %38
  %41 = xor i64 %31, %38
  %42 = mul nsw i64 %38, 3
  %43 = add nsw i64 %42, %32
  %44 = sub nsw i64 %33, %38
  %45 = add nsw i64 %40, %34
  %46 = add nsw i64 %41, %35
  %47 = add nsw i64 %43, %36
  %48 = add nsw i64 %44, %37
  br label %28, !llvm.loop !13
}

; Function Attrs: nounwind returns_twice
declare i32 @_setjmp(ptr noundef) local_unnamed_addr #3

; Function Attrs: noreturn nounwind uwtable
define dso_local void @g() local_unnamed_addr #4 {
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef 1) #9
  unreachable
}

; Function Attrs: noreturn nounwind
declare void @longjmp(ptr noundef, i32 noundef) local_unnamed_addr #5

; Function Attrs: nounwind uwtable
define dso_local void @g9b(i32 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3, i64 noundef %4, i64 noundef %5, i64 noundef %6, i64 noundef %7, i64 noundef %8) local_unnamed_addr #6 {
  %10 = add nsw i64 %2, %1
  %11 = add nsw i64 %10, %3
  %12 = add nsw i64 %11, %4
  %13 = add nsw i64 %12, %5
  %14 = add nsw i64 %13, %6
  %15 = add nsw i64 %14, %7
  %16 = add nsw i64 %15, %8
  %17 = load i64, ptr @acc, align 8, !tbaa !11
  %18 = add nsw i64 %16, %17
  store i64 %18, ptr @acc, align 8, !tbaa !11
  %19 = load i32, ptr @glim, align 4, !tbaa !10
  %20 = icmp eq i32 %0, %19
  br i1 %20, label %21, label %22

21:                                               ; preds = %9
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef 1) #9
  unreachable

22:                                               ; preds = %9
  ret void
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind returns_twice "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noreturn nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind returns_twice }
attributes #8 = { nounwind }
attributes #9 = { noreturn nounwind }

!llvm.ident = !{!0}
!llvm.module.flags = !{!1, !2, !3, !4}
!llvm.errno.tbaa = !{!5}

!0 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = !{!6, !7, i64 0}
!6 = !{!"__libc_errno", !7, i64 0}
!7 = !{!"int", !8, i64 0}
!8 = !{!"omnipotent char", !9, i64 0}
!9 = !{!"Simple C/C++ TBAA"}
!10 = !{!7, !7, i64 0}
!11 = !{!12, !12, i64 0}
!12 = !{!"long", !8, i64 0}
!13 = distinct !{!13, !14}
!14 = !{!"llvm.loop.peeled.count", i32 1}
