; ModuleID = '/tmp/tmp.NSVIJljJrO/echo.ll'
source_filename = "corpus/os-replay/src/echo.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.timespec = type { i64, i64 }

@.str = private unnamed_addr constant [11 x i8] c"%ld bytes\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
  %1 = alloca [5 x i8], align 1
  %2 = alloca %struct.timespec, align 8
  %3 = alloca %struct.timespec, align 8
  %4 = call i32 @clock_gettime(i32 noundef 1, ptr noundef %2) #3
  %5 = icmp ne i32 %4, 0
  br i1 %5, label %6, label %7

6:                                                ; preds = %0
  br label %52

7:                                                ; preds = %0
  br label %8

8:                                                ; preds = %22, %7
  %.01 = phi i64 [ 0, %7 ], [ %17, %22 ]
  %9 = getelementptr inbounds [5 x i8], ptr %1, i64 0, i64 0
  %10 = call i64 @read(i32 noundef 0, ptr noundef %9, i64 noundef 5)
  %11 = icmp slt i64 %10, 0
  br i1 %11, label %12, label %13

12:                                               ; preds = %8
  br label %52

13:                                               ; preds = %8
  %14 = icmp eq i64 %10, 0
  br i1 %14, label %15, label %16

15:                                               ; preds = %13
  br label %23

16:                                               ; preds = %13
  %17 = add nsw i64 %.01, %10
  %18 = getelementptr inbounds [5 x i8], ptr %1, i64 0, i64 0
  %19 = call i64 @write(i32 noundef 1, ptr noundef %18, i64 noundef %10)
  %20 = icmp ne i64 %19, %10
  br i1 %20, label %21, label %22

21:                                               ; preds = %16
  br label %52

22:                                               ; preds = %16
  br label %8

23:                                               ; preds = %15
  %24 = call i32 @clock_gettime(i32 noundef 1, ptr noundef %3) #3
  %25 = icmp ne i32 %24, 0
  br i1 %25, label %26, label %27

26:                                               ; preds = %23
  br label %52

27:                                               ; preds = %23
  %28 = call i32 (ptr, ...) @printf(ptr noundef @.str, i64 noundef %.01)
  %29 = getelementptr inbounds nuw %struct.timespec, ptr %3, i32 0, i32 0
  %30 = load i64, ptr %29, align 8
  %31 = getelementptr inbounds nuw %struct.timespec, ptr %2, i32 0, i32 0
  %32 = load i64, ptr %31, align 8
  %33 = icmp sgt i64 %30, %32
  br i1 %33, label %48, label %34

34:                                               ; preds = %27
  %35 = getelementptr inbounds nuw %struct.timespec, ptr %3, i32 0, i32 0
  %36 = load i64, ptr %35, align 8
  %37 = getelementptr inbounds nuw %struct.timespec, ptr %2, i32 0, i32 0
  %38 = load i64, ptr %37, align 8
  %39 = icmp eq i64 %36, %38
  br i1 %39, label %40, label %46

40:                                               ; preds = %34
  %41 = getelementptr inbounds nuw %struct.timespec, ptr %3, i32 0, i32 1
  %42 = load i64, ptr %41, align 8
  %43 = getelementptr inbounds nuw %struct.timespec, ptr %2, i32 0, i32 1
  %44 = load i64, ptr %43, align 8
  %45 = icmp sge i64 %42, %44
  br label %46

46:                                               ; preds = %40, %34
  %47 = phi i1 [ false, %34 ], [ %45, %40 ]
  br label %48

48:                                               ; preds = %46, %27
  %49 = phi i1 [ true, %27 ], [ %47, %46 ]
  %50 = zext i1 %49 to i64
  %51 = select i1 %49, i32 0, i32 1
  br label %52

52:                                               ; preds = %48, %26, %21, %12, %6
  %.0 = phi i32 [ 3, %6 ], [ 2, %12 ], [ 3, %26 ], [ %51, %48 ], [ 2, %21 ]
  ret i32 %.0
}

; Function Attrs: nounwind
declare i32 @clock_gettime(i32 noundef, ptr noundef) #1

declare i64 @read(i32 noundef, ptr noundef, i64 noundef) #2

declare i64 @write(i32 noundef, ptr noundef, i64 noundef) #2

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
