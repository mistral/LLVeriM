; ModuleID = 'src/cpp_static_local.cpp'
source_filename = "src/cpp_static_local.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@_ZL4seen = internal unnamed_addr global [3 x i32] zeroinitializer, align 4
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@_ZL5inits = internal unnamed_addr global i32 0, align 4
@_ZZL3getiE1v = internal unnamed_addr global i32 0, align 4
@_ZGVZL3getiE1v = internal global i64 0, align 8

; Function Attrs: mustprogress norecurse nounwind uwtable
define dso_local noundef range(i32 0, 2) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %ia = alloca i32, align 4
  %ib = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #7
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #7
  call void @llvm.lifetime.start.p0(ptr nonnull %ia) #7
  store i32 1, ptr %ia, align 4, !tbaa !9
  call void @llvm.lifetime.start.p0(ptr nonnull %ib) #7
  store i32 2, ptr %ib, align 4, !tbaa !9
  %call.i = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @_ZL6workerPv, ptr noundef nonnull %ia) #7
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %_ZL13create_threadPmPFPvS0_ES0_.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #8
  unreachable

_ZL13create_threadPmPFPvS0_ES0_.exit:             ; preds = %entry
  %call.i9 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @_ZL6workerPv, ptr noundef nonnull %ib) #7
  %cmp.not.i10 = icmp eq i32 %call.i9, 0
  br i1 %cmp.not.i10, label %_ZL13create_threadPmPFPvS0_ES0_.exit12, label %if.then.i11

if.then.i11:                                      ; preds = %_ZL13create_threadPmPFPvS0_ES0_.exit
  call void @abort() #8
  unreachable

_ZL13create_threadPmPFPvS0_ES0_.exit12:           ; preds = %_ZL13create_threadPmPFPvS0_ES0_.exit
  %0 = load atomic i8, ptr @_ZGVZL3getiE1v acquire, align 8
  %guard.uninitialized.i = icmp eq i8 %0, 0
  br i1 %guard.uninitialized.i, label %init.check.i, label %_ZL3geti.exit, !prof !10

init.check.i:                                     ; preds = %_ZL13create_threadPmPFPvS0_ES0_.exit12
  %1 = call i32 @__cxa_guard_acquire(ptr nonnull @_ZGVZL3getiE1v) #7
  %tobool.not.i = icmp eq i32 %1, 0
  br i1 %tobool.not.i, label %_ZL3geti.exit, label %init.i

init.i:                                           ; preds = %init.check.i
  %2 = load i32, ptr @_ZL5inits, align 4, !tbaa !9
  %add.i.i = add nsw i32 %2, 1
  store i32 %add.i.i, ptr @_ZL5inits, align 4, !tbaa !9
  store i32 7, ptr @_ZZL3getiE1v, align 4, !tbaa !9
  call void @__cxa_guard_release(ptr nonnull @_ZGVZL3getiE1v) #7
  br label %_ZL3geti.exit

_ZL3geti.exit:                                    ; preds = %_ZL13create_threadPmPFPvS0_ES0_.exit12, %init.check.i, %init.i
  %3 = load i32, ptr @_ZZL3getiE1v, align 4, !tbaa !9
  store i32 %3, ptr @_ZL4seen, align 4, !tbaa !9
  %4 = load i64, ptr %a, align 8, !tbaa !11
  %call1 = call i32 @pthread_join(i64 noundef %4, ptr noundef null) #7
  %5 = load i64, ptr %b, align 8, !tbaa !11
  %call2 = call i32 @pthread_join(i64 noundef %5, ptr noundef null) #7
  %6 = load i32, ptr @_ZL4seen, align 4, !tbaa !9
  %7 = load i32, ptr getelementptr inbounds nuw (i8, ptr @_ZL4seen, i64 4), align 4, !tbaa !9
  %cmp = icmp eq i32 %6, %7
  %8 = load i32, ptr getelementptr inbounds nuw (i8, ptr @_ZL4seen, i64 8), align 4
  %cmp3 = icmp eq i32 %7, %8
  %9 = select i1 %cmp, i1 %cmp3, i1 false
  %conv = zext i1 %9 to i32
  %10 = load i32, ptr @_ZL5inits, align 4, !tbaa !9
  %call4 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %10, i32 noundef %conv)
  %11 = load i32, ptr @_ZL5inits, align 4, !tbaa !9
  %cmp5 = icmp eq i32 %11, 1
  %12 = and i1 %9, %cmp5
  %not. = xor i1 %12, true
  %cond = zext i1 %not. to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %ib) #7
  call void @llvm.lifetime.end.p0(ptr nonnull %ia) #7
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #7
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #7
  ret i32 %cond
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nounwind uwtable
define internal noalias noundef ptr @_ZL6workerPv(ptr nofree noundef readonly captures(none) %p) #2 {
entry:
  %0 = load i32, ptr %p, align 4, !tbaa !9
  %1 = load atomic i8, ptr @_ZGVZL3getiE1v acquire, align 8
  %guard.uninitialized.i = icmp eq i8 %1, 0
  br i1 %guard.uninitialized.i, label %init.check.i, label %_ZL3geti.exit, !prof !10

init.check.i:                                     ; preds = %entry
  %2 = tail call i32 @__cxa_guard_acquire(ptr nonnull @_ZGVZL3getiE1v) #7
  %tobool.not.i = icmp eq i32 %2, 0
  br i1 %tobool.not.i, label %_ZL3geti.exit, label %init.i

init.i:                                           ; preds = %init.check.i
  %3 = load i32, ptr @_ZL5inits, align 4, !tbaa !9
  %add.i.i = add nsw i32 %3, 1
  store i32 %add.i.i, ptr @_ZL5inits, align 4, !tbaa !9
  %4 = mul i32 %0, 7
  %mul.i.i = add i32 %4, 7
  store i32 %mul.i.i, ptr @_ZZL3getiE1v, align 4, !tbaa !9
  tail call void @__cxa_guard_release(ptr nonnull @_ZGVZL3getiE1v) #7
  br label %_ZL3geti.exit

_ZL3geti.exit:                                    ; preds = %entry, %init.check.i, %init.i
  %5 = load i32, ptr @_ZZL3getiE1v, align 4, !tbaa !9
  %idxprom = sext i32 %0 to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr @_ZL4seen, i64 %idxprom
  store i32 %5, ptr %arrayidx, align 4, !tbaa !9
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #5

; Function Attrs: nofree nounwind
declare i32 @__cxa_guard_acquire(ptr) local_unnamed_addr #6

; Function Attrs: nofree nounwind
declare void @__cxa_guard_release(ptr) local_unnamed_addr #6

attributes #0 = { mustprogress norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nofree nounwind }
attributes #7 = { nounwind }
attributes #8 = { noreturn nounwind }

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
!9 = !{!6, !6, i64 0}
!10 = !{!"branch_weights", i32 1, i32 1048575}
!11 = !{!12, !12, i64 0}
!12 = !{!"long", !7, i64 0}
