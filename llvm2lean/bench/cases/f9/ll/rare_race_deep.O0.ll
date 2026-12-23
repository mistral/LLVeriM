; ModuleID = 'll/rare_race_deep.O0raw.ll'
source_filename = "src/rare_race_deep.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@gate = dso_local global i32 0, align 4
@x = dso_local global i32 0, align 4
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@ticks = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %th = alloca i64, align 8
  call void @create_thread(ptr noundef %th, ptr noundef @t, ptr noundef null)
  store atomic i32 1, ptr @gate seq_cst, align 4
  %0 = load i32, ptr @x, align 4
  %1 = load i64, ptr %th, align 8
  %call = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0)
  ret i32 0
}

; Function Attrs: noinline nounwind uwtable
define internal void @create_thread(ptr noundef %t, ptr noundef %fn, ptr noundef %arg) #0 {
entry:
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef %fn, ptr noundef %arg)
  %cmp = icmp ne i32 %call, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  call void @abort() #3
  unreachable

if.end:                                           ; preds = %entry
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @t(ptr noundef %p) #0 {
entry:
  %0 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %1 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %2 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %3 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %4 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %5 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %6 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %7 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %8 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %9 = atomicrmw add ptr @ticks, i32 1 monotonic, align 4
  %10 = load atomic i32, ptr @gate seq_cst, align 4
  %cmp = icmp eq i32 %10, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  store i32 1, ptr @x, align 4
  br label %if.end

if.end:                                           ; preds = %if.then, %entry
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
