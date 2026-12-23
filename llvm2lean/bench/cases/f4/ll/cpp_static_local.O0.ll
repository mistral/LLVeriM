; ModuleID = 'll/cpp_static_local.O0raw.ll'
source_filename = "src/cpp_static_local.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@_ZL4seen = internal global [3 x i32] zeroinitializer, align 4
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@_ZL5inits = internal global i32 0, align 4
@_ZZL3getiE1v = internal global i32 0, align 4
@_ZGVZL3getiE1v = internal global i64 0, align 8

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %ia = alloca i32, align 4
  %ib = alloca i32, align 4
  store i32 1, ptr %ia, align 4
  store i32 2, ptr %ib, align 4
  call void @_ZL13create_threadPmPFPvS0_ES0_(ptr noundef %a, ptr noundef @_ZL6workerPv, ptr noundef %ia)
  call void @_ZL13create_threadPmPFPvS0_ES0_(ptr noundef %b, ptr noundef @_ZL6workerPv, ptr noundef %ib)
  %call = call noundef i32 @_ZL3geti(i32 noundef 1)
  store i32 %call, ptr @_ZL4seen, align 4
  %0 = load i64, ptr %a, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call2 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @_ZL4seen, align 4
  %3 = load i32, ptr getelementptr inbounds nuw (i8, ptr @_ZL4seen, i64 4), align 4
  %cmp = icmp eq i32 %2, %3
  br i1 %cmp, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %entry
  %4 = load i32, ptr getelementptr inbounds nuw (i8, ptr @_ZL4seen, i64 4), align 4
  %5 = load i32, ptr getelementptr inbounds nuw (i8, ptr @_ZL4seen, i64 8), align 4
  %cmp3 = icmp eq i32 %4, %5
  br label %land.end

land.end:                                         ; preds = %land.rhs, %entry
  %6 = phi i1 [ false, %entry ], [ %cmp3, %land.rhs ]
  %conv = zext i1 %6 to i32
  %7 = load i32, ptr @_ZL5inits, align 4
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %7, i32 noundef %conv)
  %8 = load i32, ptr @_ZL5inits, align 4
  %cmp5 = icmp eq i32 %8, 1
  br i1 %cmp5, label %land.rhs6, label %land.end7

land.rhs6:                                        ; preds = %land.end
  %tobool = icmp ne i32 %conv, 0
  br label %land.end7

land.end7:                                        ; preds = %land.rhs6, %land.end
  %9 = phi i1 [ false, %land.end ], [ %tobool, %land.rhs6 ]
  %10 = zext i1 %9 to i64
  %cond = select i1 %9, i32 0, i32 1
  ret i32 %cond
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal void @_ZL13create_threadPmPFPvS0_ES0_(ptr noundef %t, ptr noundef %fn, ptr noundef %arg) #1 {
entry:
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef %fn, ptr noundef %arg)
  %cmp = icmp ne i32 %call, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  call void @abort() #5
  unreachable

if.end:                                           ; preds = %entry
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal noundef ptr @_ZL6workerPv(ptr noundef %p) #1 {
entry:
  %0 = load i32, ptr %p, align 4
  %add = add nsw i32 %0, 1
  %call = call noundef i32 @_ZL3geti(i32 noundef %add)
  %idxprom = sext i32 %0 to i64
  %arrayidx = getelementptr inbounds [3 x i32], ptr @_ZL4seen, i64 0, i64 %idxprom
  store i32 %call, ptr %arrayidx, align 4
  ret ptr null
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal noundef i32 @_ZL3geti(i32 noundef %x) #1 {
entry:
  %0 = load atomic i8, ptr @_ZGVZL3getiE1v acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !5

init.check:                                       ; preds = %entry
  %1 = call i32 @__cxa_guard_acquire(ptr @_ZGVZL3getiE1v) #4
  %tobool = icmp ne i32 %1, 0
  br i1 %tobool, label %init, label %init.end

init:                                             ; preds = %init.check
  %call = call noundef i32 @_ZL7computei(i32 noundef %x)
  store i32 %call, ptr @_ZZL3getiE1v, align 4
  call void @__cxa_guard_release(ptr @_ZGVZL3getiE1v) #4
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %2 = load i32, ptr @_ZZL3getiE1v, align 4
  ret i32 %2
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

declare i32 @printf(ptr noundef, ...) #2

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

; Function Attrs: noreturn nounwind
declare void @abort() #3

; Function Attrs: nounwind
declare i32 @__cxa_guard_acquire(ptr) #4

; Function Attrs: mustprogress noinline nounwind uwtable
define internal noundef i32 @_ZL7computei(i32 noundef %x) #1 {
entry:
  %0 = load i32, ptr @_ZL5inits, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @_ZL5inits, align 4
  %mul = mul nsw i32 %x, 7
  ret i32 %mul
}

; Function Attrs: nounwind
declare void @__cxa_guard_release(ptr) #4

attributes #0 = { mustprogress noinline norecurse nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = !{!"branch_weights", i32 1, i32 1048575}
