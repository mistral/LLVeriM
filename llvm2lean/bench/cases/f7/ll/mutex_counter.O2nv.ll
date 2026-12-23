; ModuleID = 'src/mutex_counter.c'
source_filename = "src/mutex_counter.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_mutex_t = type { i64, [32 x i8] }

@m2 = internal global %union.pthread_mutex_t zeroinitializer, align 8
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@counter = internal unnamed_addr global i32 0, align 4
@tries = internal unnamed_addr global i32 0, align 4
@busy = internal unnamed_addr global i32 0, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 2) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #5
  %call = tail call i32 @pthread_mutex_init(ptr noundef nonnull @m2, ptr noundef null) #5
  %call.i = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @work, ptr noundef null) #5
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #6
  unreachable

create_thread.exit:                               ; preds = %entry
  %call.i8 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @work, ptr noundef null) #5
  %cmp.not.i9 = icmp eq i32 %call.i8, 0
  br i1 %cmp.not.i9, label %for.body.i, label %if.then.i10

if.then.i10:                                      ; preds = %create_thread.exit
  call void @abort() #6
  unreachable

for.body.i:                                       ; preds = %create_thread.exit, %for.inc.i
  %i.010.i = phi i32 [ %inc.i, %for.inc.i ], [ 0, %create_thread.exit ]
  %call.i12 = call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %0 = load i32, ptr @counter, align 4, !tbaa !9
  %add.i = add nsw i32 %0, 1
  store i32 %add.i, ptr @counter, align 4, !tbaa !9
  %call1.i = call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %call2.i = call i32 @pthread_mutex_trylock(ptr noundef nonnull @m2) #5
  %cmp3.i = icmp eq i32 %call2.i, 0
  br i1 %cmp3.i, label %for.inc.i, label %if.else.i

if.else.i:                                        ; preds = %for.body.i
  %call6.i = call i32 @pthread_mutex_lock(ptr noundef nonnull @m2) #5
  br label %for.inc.i

for.inc.i:                                        ; preds = %if.else.i, %for.body.i
  %tries.sink11.i = phi ptr [ @busy, %if.else.i ], [ @tries, %for.body.i ]
  %1 = load i32, ptr %tries.sink11.i, align 4, !tbaa !9
  %add4.i = add nsw i32 %1, 1
  store i32 %add4.i, ptr %tries.sink11.i, align 4, !tbaa !9
  %call5.i = call i32 @pthread_mutex_unlock(ptr noundef nonnull @m2) #5
  %inc.i = add nuw nsw i32 %i.010.i, 1
  %exitcond.not.i = icmp eq i32 %inc.i, 40
  br i1 %exitcond.not.i, label %work.exit, label %for.body.i, !llvm.loop !10

work.exit:                                        ; preds = %for.inc.i
  %2 = load i64, ptr %a, align 8, !tbaa !13
  %call2 = call i32 @pthread_join(i64 noundef %2, ptr noundef null) #5
  %3 = load i64, ptr %b, align 8, !tbaa !13
  %call3 = call i32 @pthread_join(i64 noundef %3, ptr noundef null) #5
  %call4 = call i32 @pthread_mutex_destroy(ptr noundef nonnull @m2) #5
  %4 = load i32, ptr @counter, align 4, !tbaa !9
  %5 = load i32, ptr @tries, align 4, !tbaa !9
  %6 = load i32, ptr @busy, align 4, !tbaa !9
  %add = add nsw i32 %6, %5
  %call5 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %4, i32 noundef %add)
  %7 = load i32, ptr @counter, align 4, !tbaa !9
  %cmp = icmp ne i32 %7, 120
  %8 = load i32, ptr @tries, align 4
  %9 = load i32, ptr @busy, align 4
  %add6 = add nsw i32 %9, %8
  %cmp7 = icmp ne i32 %add6, 120
  %.not = select i1 %cmp, i1 true, i1 %cmp7
  %cond = zext i1 %.not to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #5
  ret i32 %cond
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

declare i32 @pthread_mutex_init(ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @work(ptr nofree readnone captures(none) %p) #0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.inc
  ret ptr null

for.body:                                         ; preds = %entry, %for.inc
  %i.010 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %0 = load i32, ptr @counter, align 4, !tbaa !9
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @counter, align 4, !tbaa !9
  %call1 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %call2 = tail call i32 @pthread_mutex_trylock(ptr noundef nonnull @m2) #5
  %cmp3 = icmp eq i32 %call2, 0
  br i1 %cmp3, label %for.inc, label %if.else

if.else:                                          ; preds = %for.body
  %call6 = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m2) #5
  br label %for.inc

for.inc:                                          ; preds = %for.body, %if.else
  %tries.sink11 = phi ptr [ @busy, %if.else ], [ @tries, %for.body ]
  %1 = load i32, ptr %tries.sink11, align 4, !tbaa !9
  %add4 = add nsw i32 %1, 1
  store i32 %add4, ptr %tries.sink11, align 4, !tbaa !9
  %call5 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m2) #5
  %inc = add nuw nsw i32 %i.010, 1
  %exitcond.not = icmp eq i32 %inc, 40
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_destroy(ptr noundef) local_unnamed_addr #2

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #4

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_trylock(ptr noundef) local_unnamed_addr #2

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
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = !{!14, !14, i64 0}
!14 = !{!"long", !7, i64 0}
