; ModuleID = 'src/condvar_pc.c'
source_filename = "src/condvar_pc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_cond_t = type { i64, [40 x i8] }

@notempty = internal global %union.pthread_cond_t zeroinitializer, align 8
@full = internal unnamed_addr global i1 false, align 4
@slot = internal unnamed_addr global i32 0, align 4
@.str = private unnamed_addr constant [9 x i8] c"%ld %ld\0A\00", align 1
@m = internal global { [40 x i8] } zeroinitializer, align 8
@notfull = internal global { [48 x i8] } zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local range(i32 -255, 256) i32 @main() local_unnamed_addr #0 {
entry:
  %t = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %t) #5
  %call = tail call i32 @pthread_cond_init(ptr noundef nonnull @notempty, ptr noundef null) #5
  %call.i = call i32 @pthread_create(ptr noundef nonnull %t, ptr noundef null, ptr noundef nonnull @producer, ptr noundef null) #5
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %for.body, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #6
  unreachable

for.cond.cleanup:                                 ; preds = %while.end
  %0 = load i64, ptr %t, align 8, !tbaa !9
  %call6 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #5
  %call7 = call i32 @pthread_cond_destroy(ptr noundef nonnull @notempty) #5
  %call8 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i64 noundef %add, i64 noundef %rem)
  %rem9 = srem i64 %add, 256
  %conv10 = trunc nsw i64 %rem9 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %t) #5
  ret i32 %conv10

for.body:                                         ; preds = %entry, %while.end
  %i.018 = phi i32 [ %inc, %while.end ], [ 1, %entry ]
  %prod.017 = phi i64 [ %rem, %while.end ], [ 1, %entry ]
  %sum.016 = phi i64 [ %add, %while.end ], [ 0, %entry ]
  %call1 = call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %.b15 = load i1, ptr @full, align 4
  br i1 %.b15, label %while.end, label %while.body

while.body:                                       ; preds = %for.body, %while.body
  %call2 = call i32 @pthread_cond_wait(ptr noundef nonnull @notempty, ptr noundef nonnull @m) #5
  %.b = load i1, ptr @full, align 4
  br i1 %.b, label %while.end, label %while.body, !llvm.loop !11

while.end:                                        ; preds = %while.body, %for.body
  %1 = load i32, ptr @slot, align 4, !tbaa !14
  %conv = sext i32 %1 to i64
  %add = add nsw i64 %sum.016, %conv
  %mul = mul nsw i64 %prod.017, %conv
  %rem = srem i64 %mul, 1000003
  store i1 false, ptr @full, align 4
  %call4 = call i32 @pthread_cond_broadcast(ptr noundef nonnull @notfull) #5
  %call5 = call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %inc = add nuw nsw i32 %i.018, 1
  %exitcond.not = icmp eq i32 %inc, 31
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !15
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

declare i32 @pthread_cond_init(ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @producer(ptr nofree readnone captures(none) %p) #0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %while.end
  ret ptr null

for.body:                                         ; preds = %entry, %while.end
  %i.07 = phi i32 [ 1, %entry ], [ %inc, %while.end ]
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %.b6 = load i1, ptr @full, align 4
  br i1 %.b6, label %while.body, label %while.end

while.body:                                       ; preds = %for.body, %while.body
  %call1 = tail call i32 @pthread_cond_wait(ptr noundef nonnull @notfull, ptr noundef nonnull @m) #5
  %.b = load i1, ptr @full, align 4
  br i1 %.b, label %while.body, label %while.end, !llvm.loop !16

while.end:                                        ; preds = %while.body, %for.body
  store i32 %i.07, ptr @slot, align 4, !tbaa !14
  store i1 true, ptr @full, align 4
  %call2 = tail call i32 @pthread_cond_signal(ptr noundef nonnull @notempty) #5
  %call3 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %inc = add nuw nsw i32 %i.07, 1
  %exitcond.not = icmp eq i32 %inc, 31
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !17
}

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_wait(ptr noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_broadcast(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_destroy(ptr noundef) local_unnamed_addr #2

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #4

declare i32 @pthread_cond_signal(ptr noundef) local_unnamed_addr #2

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { noreturn nounwind }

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
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!10, !10, i64 0}
!10 = !{!"long", !7, i64 0}
!11 = distinct !{!11, !12, !13}
!12 = !{!"llvm.loop.mustprogress"}
!13 = !{!"llvm.loop.unroll.disable"}
!14 = !{!6, !6, i64 0}
!15 = distinct !{!15, !12, !13}
!16 = distinct !{!16, !12, !13}
!17 = distinct !{!17, !12, !13}
