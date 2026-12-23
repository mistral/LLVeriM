; ModuleID = 'll/nested.O0nflraw.ll'
source_filename = "src/nested.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [5 x i8] c"%ld\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %r = alloca ptr, align 8
  call void @create_thread(ptr noundef %t, ptr noundef @mid, ptr noundef inttoptr (i64 5 to ptr))
  %0 = load i64, ptr %t, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef %r)
  %1 = load ptr, ptr %r, align 8
  %2 = ptrtoint ptr %1 to i64
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, i64 noundef %2)
  %3 = load ptr, ptr %r, align 8
  %4 = ptrtoint ptr %3 to i64
  %conv = trunc i64 %4 to i32
  ret i32 %conv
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
define internal ptr @mid(ptr noundef %p) #0 {
entry:
  %t = alloca i64, align 8
  %r = alloca ptr, align 8
  call void @create_thread(ptr noundef %t, ptr noundef @leaf, ptr noundef %p)
  %0 = load i64, ptr %t, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef %r)
  %1 = load ptr, ptr %r, align 8
  %2 = ptrtoint ptr %1 to i64
  %add = add nsw i64 %2, 1
  %3 = inttoptr i64 %add to ptr
  ret ptr %3
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: noinline nounwind uwtable
define internal ptr @leaf(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %mul = mul nsw i64 %0, 3
  %1 = inttoptr i64 %mul to ptr
  ret ptr %1
}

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
