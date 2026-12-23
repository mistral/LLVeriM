; ModuleID = 'll/dcl_singleton.O0nflraw.ll'
source_filename = "src/dcl_singleton.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_mutex_t = type { i64, [32 x i8] }
%struct.S = type { i32 }

@r0 = dso_local global i32 0, align 4
@r1 = dso_local global i32 0, align 4
@inst = dso_local global ptr null, align 8
@m = dso_local global %union.pthread_mutex_t zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t0(ptr noundef %x) #0 {
entry:
  %call = call ptr @get()
  %v = getelementptr inbounds nuw %struct.S, ptr %call, i32 0, i32 0
  %0 = load i32, ptr %v, align 4
  store i32 %0, ptr @r0, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @get() #0 {
entry:
  %0 = load atomic ptr, ptr @inst acquire, align 8
  %tobool = icmp ne ptr %0, null
  br i1 %tobool, label %if.end6, label %if.then

if.then:                                          ; preds = %entry
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  %1 = load atomic ptr, ptr @inst monotonic, align 8
  %tobool2 = icmp ne ptr %1, null
  br i1 %tobool2, label %if.end, label %if.then3

if.then3:                                         ; preds = %if.then
  %call4 = call ptr @malloc(i64 noundef 4) #3
  %v = getelementptr inbounds nuw %struct.S, ptr %call4, i32 0, i32 0
  store i32 42, ptr %v, align 4
  store atomic ptr %call4, ptr @inst release, align 8
  br label %if.end

if.end:                                           ; preds = %if.then3, %if.then
  %p.1 = phi ptr [ %1, %if.then ], [ %call4, %if.then3 ]
  %call5 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  br label %if.end6

if.end6:                                          ; preds = %if.end, %entry
  %p.0 = phi ptr [ %0, %entry ], [ %p.1, %if.end ]
  ret ptr %p.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t1(ptr noundef %x) #0 {
entry:
  %call = call ptr @get()
  %v = getelementptr inbounds nuw %struct.S, ptr %call, i32 0, i32 0
  %0 = load i32, ptr %v, align 4
  store i32 %0, ptr @r1, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @t0, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @t1, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @r0, align 4
  %3 = load i32, ptr @r1, align 4
  %add = add nsw i32 %2, %3
  ret i32 %add
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_mutex_lock(ptr noundef) #1

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #2

declare i32 @pthread_mutex_unlock(ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
