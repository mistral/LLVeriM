; ModuleID = 'll/mutex_counter.O0raw.ll'
source_filename = "src/mutex_counter.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_mutex_t = type { i64, [32 x i8] }

@m2 = internal global %union.pthread_mutex_t zeroinitializer, align 8
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@counter = internal global i32 0, align 4
@tries = internal global i32 0, align 4
@busy = internal global i32 0, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_mutex_init(ptr noundef @m2, ptr noundef null)
  call void @create_thread(ptr noundef %a, ptr noundef @work, ptr noundef null)
  call void @create_thread(ptr noundef %b, ptr noundef @work, ptr noundef null)
  %call1 = call ptr @work(ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %call4 = call i32 @pthread_mutex_destroy(ptr noundef @m2)
  %2 = load i32, ptr @counter, align 4
  %3 = load i32, ptr @tries, align 4
  %4 = load i32, ptr @busy, align 4
  %add = add nsw i32 %3, %4
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %2, i32 noundef %add)
  %5 = load i32, ptr @counter, align 4
  %cmp = icmp eq i32 %5, 120
  br i1 %cmp, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %entry
  %6 = load i32, ptr @tries, align 4
  %7 = load i32, ptr @busy, align 4
  %add6 = add nsw i32 %6, %7
  %cmp7 = icmp eq i32 %add6, 120
  br label %land.end

land.end:                                         ; preds = %land.rhs, %entry
  %8 = phi i1 [ false, %entry ], [ %cmp7, %land.rhs ]
  %9 = zext i1 %8 to i64
  %cond = select i1 %8, i32 0, i32 1
  ret i32 %cond
}

declare i32 @pthread_mutex_init(ptr noundef, ptr noundef) #1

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
define internal ptr @work(ptr noundef %p) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 40
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  %0 = load i32, ptr @counter, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @counter, align 4
  %call1 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  %call2 = call i32 @pthread_mutex_trylock(ptr noundef @m2)
  %cmp3 = icmp eq i32 %call2, 0
  br i1 %cmp3, label %if.then, label %if.else

if.then:                                          ; preds = %for.body
  %1 = load i32, ptr @tries, align 4
  %add4 = add nsw i32 %1, 1
  store i32 %add4, ptr @tries, align 4
  %call5 = call i32 @pthread_mutex_unlock(ptr noundef @m2)
  br label %if.end

if.else:                                          ; preds = %for.body
  %call6 = call i32 @pthread_mutex_lock(ptr noundef @m2)
  %2 = load i32, ptr @busy, align 4
  %add7 = add nsw i32 %2, 1
  store i32 %add7, ptr @busy, align 4
  %call8 = call i32 @pthread_mutex_unlock(ptr noundef @m2)
  br label %if.end

if.end:                                           ; preds = %if.else, %if.then
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_mutex_destroy(ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_mutex_unlock(ptr noundef) #1

declare i32 @pthread_mutex_trylock(ptr noundef) #1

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
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
