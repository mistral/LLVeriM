; ModuleID = 'sys_libc.c'
source_filename = "sys_libc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.buf = private unnamed_addr constant [6 x i8] c"hello\0A", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 {
  %1 = alloca i32, align 4
  %2 = alloca [6 x i8], align 1
  %3 = alloca i64, align 8
  store i32 0, ptr %1, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %2, ptr align 1 @__const.main.buf, i64 6, i1 false)
  store i64 6, ptr %3, align 8
  %4 = getelementptr inbounds [6 x i8], ptr %2, i64 0, i64 0
  %5 = load i64, ptr %3, align 8
  %6 = call i64 (i64, ...) @syscall(i64 noundef 1, i32 noundef 1, ptr noundef %4, i64 noundef %5) #4
  %7 = icmp ne i64 %6, 6
  br i1 %7, label %8, label %9

8:                                                ; preds = %0
  store i32 1, ptr %1, align 4
  br label %22

9:                                                ; preds = %0
  %10 = call i64 (i64, ...) @syscall(i64 noundef 39) #4
  %11 = icmp sle i64 %10, 0
  br i1 %11, label %12, label %13

12:                                               ; preds = %9
  store i32 2, ptr %1, align 4
  br label %22

13:                                               ; preds = %9
  %14 = call i64 (i64, ...) @syscall(i64 noundef 3, i32 noundef -1) #4
  %15 = icmp ne i64 %14, -1
  br i1 %15, label %20, label %16

16:                                               ; preds = %13
  %17 = call ptr @__errno_location() #5
  %18 = load i32, ptr %17, align 4
  %19 = icmp ne i32 %18, 9
  br i1 %19, label %20, label %21

20:                                               ; preds = %16, %13
  store i32 3, ptr %1, align 4
  br label %22

21:                                               ; preds = %16
  store i32 0, ptr %1, align 4
  br label %22

22:                                               ; preds = %21, %20, %12, %8
  %23 = load i32, ptr %1, align 4
  ret i32 %23
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nounwind
declare i64 @syscall(i64 noundef, ...) #2

; Function Attrs: nounwind willreturn memory(none)
declare ptr @__errno_location() #3

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind willreturn memory(none) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { nounwind willreturn memory(none) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
