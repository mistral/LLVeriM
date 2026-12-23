; ModuleID = 'll/deadlock_ab_fixed.O0nflraw.ll'
source_filename = "src/deadlock_ab_fixed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local global i32 0, align 4
@a = internal global { [40 x i8] } zeroinitializer, align 8
@b = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %u = alloca i64, align 8
  %v = alloca i64, align 8
  call void @create_thread(ptr noundef %u, ptr noundef @t1, ptr noundef null)
  call void @create_thread(ptr noundef %v, ptr noundef @t2, ptr noundef null)
  %0 = load i64, ptr %u, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %v, align 8
  %call1 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @x, align 4
  ret i32 %2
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
define internal ptr @t1(ptr noundef %p) #0 {
entry:
  %call = call i32 @pthread_mutex_lock(ptr noundef @a)
  %call1 = call i32 @pthread_mutex_lock(ptr noundef @b)
  %0 = load i32, ptr @x, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4
  %call2 = call i32 @pthread_mutex_unlock(ptr noundef @b)
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef @a)
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @t2(ptr noundef %p) #0 {
entry:
  %call = call i32 @pthread_mutex_lock(ptr noundef @a)
  %call1 = call i32 @pthread_mutex_lock(ptr noundef @b)
  %0 = load i32, ptr @x, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4
  %call2 = call i32 @pthread_mutex_unlock(ptr noundef @b)
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef @a)
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_mutex_unlock(ptr noundef) #1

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
