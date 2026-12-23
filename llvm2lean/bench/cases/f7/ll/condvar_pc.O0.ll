; ModuleID = 'll/condvar_pc.O0raw.ll'
source_filename = "src/condvar_pc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_cond_t = type { i64, [40 x i8] }

@notempty = internal global %union.pthread_cond_t zeroinitializer, align 8
@full = internal global i32 0, align 4
@slot = internal global i32 0, align 4
@.str = private unnamed_addr constant [9 x i8] c"%ld %ld\0A\00", align 1
@m = internal global { [40 x i8] } zeroinitializer, align 8
@notfull = internal global { [48 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_cond_init(ptr noundef @notempty, ptr noundef null)
  call void @create_thread(ptr noundef %t, ptr noundef @producer, ptr noundef null)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %prod.0 = phi i64 [ 1, %entry ], [ %rem, %for.inc ]
  %sum.0 = phi i64 [ 0, %entry ], [ %add, %for.inc ]
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp sle i32 %i.0, 30
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call1 = call i32 @pthread_mutex_lock(ptr noundef @m)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %0 = load i32, ptr @full, align 4
  %tobool = icmp ne i32 %0, 0
  %lnot = xor i1 %tobool, true
  br i1 %lnot, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %call2 = call i32 @pthread_cond_wait(ptr noundef @notempty, ptr noundef @m)
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  %1 = load i32, ptr @slot, align 4
  %conv = sext i32 %1 to i64
  %add = add nsw i64 %sum.0, %conv
  %2 = load i32, ptr @slot, align 4
  %conv3 = sext i32 %2 to i64
  %mul = mul nsw i64 %prod.0, %conv3
  %rem = srem i64 %mul, 1000003
  store i32 0, ptr @full, align 4
  %call4 = call i32 @pthread_cond_broadcast(ptr noundef @notfull)
  %call5 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  %3 = load i64, ptr %t, align 8
  %call6 = call i32 @pthread_join(i64 noundef %3, ptr noundef null)
  %call7 = call i32 @pthread_cond_destroy(ptr noundef @notempty)
  %call8 = call i32 (ptr, ...) @printf(ptr noundef @.str, i64 noundef %sum.0, i64 noundef %prod.0)
  %rem9 = srem i64 %sum.0, 256
  %conv10 = trunc i64 %rem9 to i32
  ret i32 %conv10
}

declare i32 @pthread_cond_init(ptr noundef, ptr noundef) #1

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
define internal ptr @producer(ptr noundef %p) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp sle i32 %i.0, 30
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %0 = load i32, ptr @full, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %call1 = call i32 @pthread_cond_wait(ptr noundef @notfull, ptr noundef @m)
  br label %while.cond, !llvm.loop !8

while.end:                                        ; preds = %while.cond
  store i32 %i.0, ptr @slot, align 4
  store i32 1, ptr @full, align 4
  %call2 = call i32 @pthread_cond_signal(ptr noundef @notempty)
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end:                                          ; preds = %for.cond
  ret ptr null
}

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_cond_wait(ptr noundef, ptr noundef) #1

declare i32 @pthread_cond_broadcast(ptr noundef) #1

declare i32 @pthread_mutex_unlock(ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_cond_destroy(ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

declare i32 @pthread_cond_signal(ptr noundef) #1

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
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
