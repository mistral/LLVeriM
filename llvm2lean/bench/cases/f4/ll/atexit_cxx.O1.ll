; ModuleID = 'src/atexit_cxx.cpp'
source_filename = "src/atexit_cxx.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Noisy = type { i32 }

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
define dso_local noundef i32 @_Z5firstv() local_unnamed_addr #0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ5firstvE1a acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !9

init.check:                                       ; preds = %entry
  %1 = tail call i32 @__cxa_guard_acquire(ptr nonnull @_ZGVZ5firstvE1a) #5
  %tobool.not = icmp eq i32 %1, 0
  br i1 %tobool.not, label %init.end, label %init

init:                                             ; preds = %init.check
  store i32 1, ptr @_ZZ5firstvE1a, align 4, !tbaa !10
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef 1)
  %2 = tail call i32 @__cxa_atexit(ptr nonnull @_ZN5NoisyD2Ev, ptr nonnull @_ZZ5firstvE1a, ptr nonnull @__dso_handle) #5
  tail call void @__cxa_guard_release(ptr nonnull @_ZGVZ5firstvE1a) #5
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %3 = load i32, ptr @_ZZ5firstvE1a, align 4, !tbaa !10
  ret i32 %3
}

; Function Attrs: nofree nounwind
declare i32 @__cxa_guard_acquire(ptr) local_unnamed_addr #1

; Function Attrs: mustprogress nounwind uwtable
define linkonce_odr dso_local void @_ZN5NoisyD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %this) unnamed_addr #2 comdat align 2 {
entry:
  %0 = load i32, ptr %this, align 4, !tbaa !10
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %0)
  ret void
}

; Function Attrs: nofree nounwind
declare i32 @__cxa_atexit(ptr, ptr, ptr) local_unnamed_addr #1

; Function Attrs: nofree nounwind
declare void @__cxa_guard_release(ptr) local_unnamed_addr #1

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z6secondv() local_unnamed_addr #0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ6secondvE1b acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !9

init.check:                                       ; preds = %entry
  %1 = tail call i32 @__cxa_guard_acquire(ptr nonnull @_ZGVZ6secondvE1b) #5
  %tobool.not = icmp eq i32 %1, 0
  br i1 %tobool.not, label %init.end, label %init

init:                                             ; preds = %init.check
  store i32 2, ptr @_ZZ6secondvE1b, align 4, !tbaa !10
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef 2)
  %2 = tail call i32 @__cxa_atexit(ptr nonnull @_ZN5NoisyD2Ev, ptr nonnull @_ZZ6secondvE1b, ptr nonnull @__dso_handle) #5
  tail call void @__cxa_guard_release(ptr nonnull @_ZGVZ6secondvE1b) #5
  br label %init.end

init.end:                                         ; preds = %init, %init.check, %entry
  %3 = load i32, ptr @_ZZ6secondvE1b, align 4, !tbaa !10
  ret i32 %3
}

; Function Attrs: mustprogress norecurse nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #3 {
entry:
  %call = tail call noundef i32 @_Z6secondv()
  %call1 = tail call noundef i32 @_Z5firstv()
  %add = add nsw i32 %call1, %call
  %call2 = tail call noundef i32 @_Z6secondv()
  %add3 = add nsw i32 %add, %call2
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add3)
  ret i32 %add3
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

attributes #0 = { mustprogress noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind }
attributes #2 = { mustprogress nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C++ TBAA"}
!9 = !{!"branch_weights", i32 1, i32 1048575}
!10 = !{!11, !6, i64 0}
!11 = !{!"_ZTS5Noisy", !6, i64 0}
