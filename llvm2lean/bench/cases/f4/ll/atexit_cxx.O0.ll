; ModuleID = 'll/atexit_cxx.O0raw.ll'
source_filename = "src/atexit_cxx.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Noisy = type { i32 }

$_ZN5NoisyC2Ei = comdat any

$_ZN5NoisyD2Ev = comdat any

@_ZZ5firstvE1a = internal global %struct.Noisy zeroinitializer, align 4
@_ZGVZ5firstvE1a = internal global i64 0, align 8
@__dso_handle = external hidden global i8
@_ZZ6secondvE1b = internal global %struct.Noisy zeroinitializer, align 4
@_ZGVZ6secondvE1b = internal global i64 0, align 8
@.str = private unnamed_addr constant [9 x i8] c"main %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"ctor %d\0A\00", align 1
@.str.2 = private unnamed_addr constant [9 x i8] c"dtor %d\0A\00", align 1

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z5firstv() #0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ5firstvE1a acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !5

init.check:                                       ; preds = %entry
  %1 = call i32 @__cxa_guard_acquire(ptr @_ZGVZ5firstvE1a) #1
  %tobool = icmp ne i32 %1, 0
  br i1 %tobool, label %init, label %init.end

init:                                             ; preds = %init.check
  call void @_ZN5NoisyC2Ei(ptr noundef nonnull align 4 dereferenceable(4) @_ZZ5firstvE1a, i32 noundef 1)
  %2 = call i32 @__cxa_atexit(ptr @_ZN5NoisyD2Ev, ptr @_ZZ5firstvE1a, ptr @__dso_handle) #1
  call void @__cxa_guard_release(ptr @_ZGVZ5firstvE1a) #1
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %3 = load i32, ptr @_ZZ5firstvE1a, align 4
  ret i32 %3
}

; Function Attrs: nounwind
declare i32 @__cxa_guard_acquire(ptr) #1

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5NoisyC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %this, i32 noundef %i) unnamed_addr #0 comdat align 2 {
entry:
  %id = getelementptr inbounds nuw %struct.Noisy, ptr %this, i32 0, i32 0
  store i32 %i, ptr %id, align 4
  %id2 = getelementptr inbounds nuw %struct.Noisy, ptr %this, i32 0, i32 0
  %0 = load i32, ptr %id2, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %0)
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5NoisyD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %this) unnamed_addr #0 comdat align 2 {
entry:
  %id = getelementptr inbounds nuw %struct.Noisy, ptr %this, i32 0, i32 0
  %0 = load i32, ptr %id, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %0)
  ret void
}

; Function Attrs: nounwind
declare i32 @__cxa_atexit(ptr, ptr, ptr) #1

; Function Attrs: nounwind
declare void @__cxa_guard_release(ptr) #1

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z6secondv() #0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ6secondvE1b acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !5

init.check:                                       ; preds = %entry
  %1 = call i32 @__cxa_guard_acquire(ptr @_ZGVZ6secondvE1b) #1
  %tobool = icmp ne i32 %1, 0
  br i1 %tobool, label %init, label %init.end

init:                                             ; preds = %init.check
  call void @_ZN5NoisyC2Ei(ptr noundef nonnull align 4 dereferenceable(4) @_ZZ6secondvE1b, i32 noundef 2)
  %2 = call i32 @__cxa_atexit(ptr @_ZN5NoisyD2Ev, ptr @_ZZ6secondvE1b, ptr @__dso_handle) #1
  call void @__cxa_guard_release(ptr @_ZGVZ6secondvE1b) #1
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %3 = load i32, ptr @_ZZ6secondvE1b, align 4
  ret i32 %3
}

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #2 {
entry:
  %call = call noundef i32 @_Z6secondv()
  %call1 = call noundef i32 @_Z5firstv()
  %add = add nsw i32 %call, %call1
  %call2 = call noundef i32 @_Z6secondv()
  %add3 = add nsw i32 %add, %call2
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add3)
  ret i32 %add3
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
