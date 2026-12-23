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

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @f(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  %8 = alloca i64, align 8
  %9 = alloca i64, align 8
  %10 = alloca i64, align 8
  %11 = alloca i64, align 8
  %12 = alloca i64, align 8
  %13 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %14 = load volatile i32, ptr @vfirst, align 4
  store i32 %14, ptr %3, align 4
  store i32 0, ptr %4, align 4
  %15 = load volatile i64, ptr @vs, align 16
  store i64 %15, ptr %5, align 8
  %16 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 8), align 8
  store i64 %16, ptr %6, align 8
  %17 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 16), align 16
  store i64 %17, ptr %7, align 8
  %18 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 24), align 8
  store i64 %18, ptr %8, align 8
  %19 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 32), align 16
  store i64 %19, ptr %9, align 8
  %20 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 40), align 8
  store i64 %20, ptr %10, align 8
  %21 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 48), align 16
  store i64 %21, ptr %11, align 8
  %22 = load volatile i64, ptr getelementptr inbounds nuw (i8, ptr @vs, i64 56), align 8
  store i64 %22, ptr %12, align 8
  %23 = load i32, ptr %2, align 4
  store i32 %23, ptr %13, align 4
  br label %24

24:                                               ; preds = %74, %1
  %25 = load i32, ptr %3, align 4
  %26 = icmp ne i32 %25, 0
  br i1 %26, label %27, label %35

27:                                               ; preds = %24
  store i32 0, ptr %3, align 4
  %28 = load i32, ptr %13, align 4
  %29 = add nsw i32 %28, 1
  store i32 %29, ptr %4, align 4
  %30 = call i32 @_setjmp(ptr noundef @b) #6
  %31 = icmp ne i32 %30, 0
  br i1 %31, label %32, label %34

32:                                               ; preds = %27
  %33 = load i32, ptr %4, align 4
  ret i32 %33

34:                                               ; preds = %27
  br label %35

35:                                               ; preds = %34, %24
  %36 = load i32, ptr %13, align 4
  %37 = load i64, ptr %5, align 8
  %38 = load i64, ptr %6, align 8
  %39 = load i64, ptr %7, align 8
  %40 = load i64, ptr %8, align 8
  %41 = load i64, ptr %9, align 8
  %42 = load i64, ptr %10, align 8
  %43 = load i64, ptr %11, align 8
  %44 = load i64, ptr %12, align 8
  call void @g9b(i32 noundef %36, i64 noundef %37, i64 noundef %38, i64 noundef %39, i64 noundef %40, i64 noundef %41, i64 noundef %42, i64 noundef %43, i64 noundef %44)
  %45 = load i32, ptr %13, align 4
  %46 = sext i32 %45 to i64
  %47 = load i64, ptr %5, align 8
  %48 = add nsw i64 %47, %46
  store i64 %48, ptr %5, align 8
  %49 = load i32, ptr %13, align 4
  %50 = sext i32 %49 to i64
  %51 = load i64, ptr %6, align 8
  %52 = xor i64 %51, %50
  store i64 %52, ptr %6, align 8
  %53 = load i32, ptr %13, align 4
  %54 = sext i32 %53 to i64
  %55 = mul nsw i64 3, %54
  %56 = load i64, ptr %7, align 8
  %57 = add nsw i64 %56, %55
  store i64 %57, ptr %7, align 8
  %58 = load i32, ptr %13, align 4
  %59 = sext i32 %58 to i64
  %60 = load i64, ptr %8, align 8
  %61 = sub nsw i64 %60, %59
  store i64 %61, ptr %8, align 8
  %62 = load i64, ptr %5, align 8
  %63 = load i64, ptr %9, align 8
  %64 = add nsw i64 %63, %62
  store i64 %64, ptr %9, align 8
  %65 = load i64, ptr %6, align 8
  %66 = load i64, ptr %10, align 8
  %67 = add nsw i64 %66, %65
  store i64 %67, ptr %10, align 8
  %68 = load i64, ptr %7, align 8
  %69 = load i64, ptr %11, align 8
  %70 = add nsw i64 %69, %68
  store i64 %70, ptr %11, align 8
  %71 = load i64, ptr %8, align 8
  %72 = load i64, ptr %12, align 8
  %73 = add nsw i64 %72, %71
  store i64 %73, ptr %12, align 8
  br label %74

74:                                               ; preds = %35
  %75 = load i32, ptr %13, align 4
  %76 = add nsw i32 %75, 1
  store i32 %76, ptr %13, align 4
  br label %24
}

; Function Attrs: nounwind returns_twice
declare i32 @_setjmp(ptr noundef) #2

; Function Attrs: noreturn nounwind uwtable
define dso_local void @g() local_unnamed_addr #3 {
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef 1) #7
  unreachable
}

; Function Attrs: noreturn nounwind
declare void @longjmp(ptr noundef, i32 noundef) local_unnamed_addr #4

; Function Attrs: nounwind uwtable
define dso_local void @g9b(i32 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3, i64 noundef %4, i64 noundef %5, i64 noundef %6, i64 noundef %7, i64 noundef %8) #5 {
  %10 = add nsw i64 %2, %1
  %11 = add nsw i64 %10, %3
  %12 = add nsw i64 %11, %4
  %13 = add nsw i64 %12, %5
  %14 = add nsw i64 %13, %6
  %15 = add nsw i64 %14, %7
  %16 = add nsw i64 %15, %8
  %17 = load i64, ptr @acc, align 8, !tbaa !10
  %18 = add nsw i64 %16, %17
  store i64 %18, ptr @acc, align 8, !tbaa !10
  %19 = load i32, ptr @glim, align 4, !tbaa !12
  %20 = icmp eq i32 %0, %19
  br i1 %20, label %21, label %22

21:                                               ; preds = %9
  tail call void @longjmp(ptr noundef nonnull @b, i32 noundef 1) #7
  unreachable

22:                                               ; preds = %9
  ret void
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind returns_twice "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind returns_twice }
attributes #7 = { noreturn nounwind }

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
!10 = !{!11, !11, i64 0}
!11 = !{!"long", !8, i64 0}
!12 = !{!7, !7, i64 0}
