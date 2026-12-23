; ModuleID = 'src/detach_outlive.c'
source_filename = "src/detach_outlive.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@done = internal unnamed_addr global i1 false, align 4
@value = internal unnamed_addr global i1 false, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8
@c = internal global { [48 x i8] } zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 10) i32 @main() local_unnamed_addr #0 {
entry:
  %t = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %t) #4
  %call.i = call i32 @pthread_create(ptr noundef nonnull %t, ptr noundef null, ptr noundef nonnull @worker, ptr noundef null) #4
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #5
  unreachable

create_thread.exit:                               ; preds = %entry
  %0 = load i64, ptr %t, align 8, !tbaa !9
  %call = call i32 @pthread_detach(i64 noundef %0) #4
  %call1 = call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #4
  %.b5 = load i1, ptr @done, align 4
  br i1 %.b5, label %while.end, label %while.body

while.body:                                       ; preds = %create_thread.exit, %while.body
  %call2 = call i32 @pthread_cond_wait(ptr noundef nonnull @c, ptr noundef nonnull @m) #4
  %.b = load i1, ptr @done, align 4
  br i1 %.b, label %while.end, label %while.body, !llvm.loop !11

while.end:                                        ; preds = %while.body, %create_thread.exit
  %.b4 = load i1, ptr @value, align 4
  %1 = select i1 %.b4, i32 9, i32 0
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %t) #4
  ret i32 %1
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @worker(ptr nofree readnone captures(none) %p) #0 {
entry:
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #4
  store i1 true, ptr @value, align 4
  store i1 true, ptr @done, align 4
  %call1 = tail call i32 @pthread_cond_signal(ptr noundef nonnull @c) #4
  %call2 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #4
  ret ptr null
}

declare i32 @pthread_detach(i64 noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_wait(ptr noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

declare i32 @pthread_cond_signal(ptr noundef) local_unnamed_addr #2

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { noreturn nounwind }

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
