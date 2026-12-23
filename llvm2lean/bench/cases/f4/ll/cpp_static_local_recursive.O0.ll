; ModuleID = 'll/cpp_static_local_recursive.O0raw.ll'
source_filename = "src/cpp_static_local_recursive.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@_ZL8attempts = internal global i32 0, align 4
@_ZZ3getiE1v = internal global i32 0, align 4
@_ZGVZ3getiE1v = internal global i64 0, align 8
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z7computei(i32 noundef %x) #0 {
entry:
  %0 = load i32, ptr @_ZL8attempts, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @_ZL8attempts, align 4
  %1 = load i32, ptr @_ZL8attempts, align 4
  %cmp = icmp eq i32 %1, 1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %add1 = add nsw i32 %x, 1
  %call = call noundef i32 @_Z3geti(i32 noundef %add1)
  %add2 = add nsw i32 %call, 1
  br label %return

if.end:                                           ; preds = %entry
  %mul = mul nsw i32 %x, 7
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ %add2, %if.then ], [ %mul, %if.end ]
  ret i32 %retval.0
}

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z3geti(i32 noundef %x) #0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ3getiE1v acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !5

init.check:                                       ; preds = %entry
  %1 = call i32 @__cxa_guard_acquire(ptr @_ZGVZ3getiE1v) #1
  %tobool = icmp ne i32 %1, 0
  br i1 %tobool, label %init, label %init.end

init:                                             ; preds = %init.check
  %call = call noundef i32 @_Z7computei(i32 noundef %x)
  store i32 %call, ptr @_ZZ3getiE1v, align 4
  call void @__cxa_guard_release(ptr @_ZGVZ3getiE1v) #1
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %2 = load i32, ptr @_ZZ3getiE1v, align 4
  ret i32 %2
}

; Function Attrs: nounwind
declare i32 @__cxa_guard_acquire(ptr) #1

; Function Attrs: nounwind
declare void @__cxa_guard_release(ptr) #1

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #2 {
entry:
  %call = call noundef i32 @_Z3geti(i32 noundef 2)
  %0 = load i32, ptr @_ZL8attempts, align 4
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %0)
  ret i32 %call
}

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind }
attributes #2 = { mustprogress noinline norecurse nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = !{!"branch_weights", i32 1, i32 1048575}
