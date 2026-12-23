; ModuleID = 'll/tls_counter.O0raw.ll'
source_filename = "src/tls_counter.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@out = internal global [2 x i32] zeroinitializer, align 4
@tls = internal thread_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @bump(i32 noundef 1)
  call void @create_thread(ptr noundef %a, ptr noundef @worker, ptr noundef null)
  call void @create_thread(ptr noundef %b, ptr noundef @worker, ptr noundef inttoptr (i64 1 to ptr))
  %0 = load i64, ptr %a, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call1 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @out, align 4
  %mul = mul nsw i32 %2, 100
  %3 = load i32, ptr getelementptr inbounds nuw (i8, ptr @out, i64 4), align 4
  %mul2 = mul nsw i32 %3, 10
  %add = add nsw i32 %mul, %mul2
  %4 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %5 = load i32, ptr %4, align 4
  %add3 = add nsw i32 %add, %5
  ret i32 %add3
}

; Function Attrs: noinline nounwind uwtable
define internal void @bump(i32 noundef %k) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %j.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %j.0, %k
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %0 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %1 = load i32, ptr %0, align 4
  %add = add nsw i32 %1, 1
  %2 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  store i32 %add, ptr %2, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %j.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal void @create_thread(ptr noundef %t, ptr noundef %fn, ptr noundef %arg) #0 {
entry:
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef %fn, ptr noundef %arg)
  %cmp = icmp ne i32 %call, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  call void @abort() #4
  unreachable

if.end:                                           ; preds = %entry
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @worker(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  %add = add nsw i32 %conv, 2
  call void @bump(i32 noundef %add)
  %1 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %2 = load i32, ptr %1, align 4
  %idxprom = sext i32 %conv to i64
  %arrayidx = getelementptr inbounds [2 x i32], ptr @out, i64 0, i64 %idxprom
  store i32 %2, ptr %arrayidx, align 4
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare nonnull ptr @llvm.threadlocal.address.p0(ptr nonnull) #2

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
