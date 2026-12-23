; ModuleID = 'll/condvar_bb.O0raw.ll'
source_filename = "src/condvar_bb.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@sums = internal global [2 x i32] zeroinitializer, align 4
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@count = internal global i32 0, align 4
@buf = internal global [2 x i32] zeroinitializer, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8
@notempty = internal global { [48 x i8] } zeroinitializer, align 8
@notfull = internal global { [48 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %pr = alloca [2 x i64], align 16
  %co = alloca [2 x i64], align 16
  %arrayidx = getelementptr inbounds [2 x i64], ptr %co, i64 0, i64 0
  call void @create_thread(ptr noundef %arrayidx, ptr noundef @consumer, ptr noundef null)
  %arrayidx1 = getelementptr inbounds [2 x i64], ptr %co, i64 0, i64 1
  call void @create_thread(ptr noundef %arrayidx1, ptr noundef @consumer, ptr noundef inttoptr (i64 1 to ptr))
  %arrayidx2 = getelementptr inbounds [2 x i64], ptr %pr, i64 0, i64 0
  call void @create_thread(ptr noundef %arrayidx2, ptr noundef @producer, ptr noundef null)
  %arrayidx3 = getelementptr inbounds [2 x i64], ptr %pr, i64 0, i64 1
  call void @create_thread(ptr noundef %arrayidx3, ptr noundef @producer, ptr noundef inttoptr (i64 10 to ptr))
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %k.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %k.0, 2
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %k.0 to i64
  %arrayidx4 = getelementptr inbounds [2 x i64], ptr %pr, i64 0, i64 %idxprom
  %0 = load i64, ptr %arrayidx4, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %idxprom5 = sext i32 %k.0 to i64
  %arrayidx6 = getelementptr inbounds [2 x i64], ptr %co, i64 0, i64 %idxprom5
  %1 = load i64, ptr %arrayidx6, align 8
  %call7 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %2 = load i32, ptr @sums, align 4
  %3 = load i32, ptr getelementptr inbounds nuw (i8, ptr @sums, i64 4), align 4
  %add = add nsw i32 %2, %3
  %call8 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add)
  ret i32 %add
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
define internal ptr @consumer(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 3
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %1 = load i32, ptr @count, align 4
  %cmp2 = icmp eq i32 %1, 0
  br i1 %cmp2, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %call4 = call i32 @pthread_cond_wait(ptr noundef @notempty, ptr noundef @m)
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  %2 = load i32, ptr @count, align 4
  %sub = sub nsw i32 %2, 1
  store i32 %sub, ptr @count, align 4
  %3 = load i32, ptr @count, align 4
  %idxprom = sext i32 %3 to i64
  %arrayidx = getelementptr inbounds [2 x i32], ptr @buf, i64 0, i64 %idxprom
  %4 = load i32, ptr %arrayidx, align 4
  %add = add nsw i32 %s.0, %4
  %call5 = call i32 @pthread_cond_signal(ptr noundef @notfull)
  %call6 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  %idxprom7 = sext i32 %conv to i64
  %arrayidx8 = getelementptr inbounds [2 x i32], ptr @sums, i64 0, i64 %idxprom7
  store i32 %s.0, ptr %arrayidx8, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @producer(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp sle i32 %i.0, 3
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %1 = load i32, ptr @count, align 4
  %cmp2 = icmp eq i32 %1, 2
  br i1 %cmp2, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %call4 = call i32 @pthread_cond_wait(ptr noundef @notfull, ptr noundef @m)
  br label %while.cond, !llvm.loop !9

while.end:                                        ; preds = %while.cond
  %add = add nsw i32 %conv, %i.0
  %2 = load i32, ptr @count, align 4
  %idxprom = sext i32 %2 to i64
  %arrayidx = getelementptr inbounds [2 x i32], ptr @buf, i64 0, i64 %idxprom
  store i32 %add, ptr %arrayidx, align 4
  %3 = load i32, ptr @count, align 4
  %add5 = add nsw i32 %3, 1
  store i32 %add5, ptr @count, align 4
  %call6 = call i32 @pthread_cond_signal(ptr noundef @notempty)
  %call7 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !10

for.end:                                          ; preds = %for.cond
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_cond_wait(ptr noundef, ptr noundef) #1

declare i32 @pthread_cond_signal(ptr noundef) #1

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
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
!10 = distinct !{!10, !6}
