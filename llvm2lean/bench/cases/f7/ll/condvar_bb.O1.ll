; ModuleID = 'src/condvar_bb.c'
source_filename = "src/condvar_bb.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@sums = internal unnamed_addr global [2 x i32] zeroinitializer, align 4
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@count = internal unnamed_addr global i32 0, align 4
@buf = internal unnamed_addr global [2 x i32] zeroinitializer, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8
@notempty = internal global { [48 x i8] } zeroinitializer, align 8
@notfull = internal global { [48 x i8] } zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  %pr = alloca [2 x i64], align 16
  %co = alloca [2 x i64], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %pr) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %co) #5
  %call.i = call i32 @pthread_create(ptr noundef nonnull %co, ptr noundef null, ptr noundef nonnull @consumer, ptr noundef null) #5
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #6
  unreachable

create_thread.exit:                               ; preds = %entry
  %arrayidx1 = getelementptr inbounds nuw i8, ptr %co, i64 8
  %call.i13 = call i32 @pthread_create(ptr noundef nonnull %arrayidx1, ptr noundef null, ptr noundef nonnull @consumer, ptr noundef nonnull inttoptr (i64 1 to ptr)) #5
  %cmp.not.i14 = icmp eq i32 %call.i13, 0
  br i1 %cmp.not.i14, label %create_thread.exit16, label %if.then.i15

if.then.i15:                                      ; preds = %create_thread.exit
  call void @abort() #6
  unreachable

create_thread.exit16:                             ; preds = %create_thread.exit
  %call.i17 = call i32 @pthread_create(ptr noundef nonnull %pr, ptr noundef null, ptr noundef nonnull @producer, ptr noundef null) #5
  %cmp.not.i18 = icmp eq i32 %call.i17, 0
  br i1 %cmp.not.i18, label %create_thread.exit20, label %if.then.i19

if.then.i19:                                      ; preds = %create_thread.exit16
  call void @abort() #6
  unreachable

create_thread.exit20:                             ; preds = %create_thread.exit16
  %arrayidx3 = getelementptr inbounds nuw i8, ptr %pr, i64 8
  %call.i21 = call i32 @pthread_create(ptr noundef nonnull %arrayidx3, ptr noundef null, ptr noundef nonnull @producer, ptr noundef nonnull inttoptr (i64 10 to ptr)) #5
  %cmp.not.i22 = icmp eq i32 %call.i21, 0
  br i1 %cmp.not.i22, label %for.body, label %if.then.i23

if.then.i23:                                      ; preds = %create_thread.exit20
  call void @abort() #6
  unreachable

for.cond.cleanup:                                 ; preds = %for.body
  %0 = load i32, ptr @sums, align 4, !tbaa !9
  %1 = load i32, ptr getelementptr inbounds nuw (i8, ptr @sums, i64 4), align 4, !tbaa !9
  %add = add nsw i32 %1, %0
  %call8 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add)
  call void @llvm.lifetime.end.p0(ptr nonnull %co) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %pr) #5
  ret i32 %add

for.body:                                         ; preds = %create_thread.exit20, %for.body
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body ], [ 0, %create_thread.exit20 ]
  %arrayidx4 = getelementptr inbounds nuw [8 x i8], ptr %pr, i64 %indvars.iv
  %2 = load i64, ptr %arrayidx4, align 8, !tbaa !10
  %call = call i32 @pthread_join(i64 noundef %2, ptr noundef null) #5
  %arrayidx6 = getelementptr inbounds nuw [8 x i8], ptr %co, i64 %indvars.iv
  %3 = load i64, ptr %arrayidx6, align 8, !tbaa !10
  %call7 = call i32 @pthread_join(i64 noundef %3, ptr noundef null) #5
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %cmp = icmp eq i64 %indvars.iv, 0
  br i1 %cmp, label %for.body, label %for.cond.cleanup, !llvm.loop !12
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @consumer(ptr noundef %p) #0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %while.end
  %0 = ptrtoint ptr %p to i64
  %sext = shl i64 %0, 32
  %1 = ashr exact i64 %sext, 30
  %arrayidx8 = getelementptr inbounds i8, ptr @sums, i64 %1
  store i32 %add, ptr %arrayidx8, align 4, !tbaa !9
  ret ptr null

for.body:                                         ; preds = %entry, %while.end
  %i.013 = phi i32 [ 0, %entry ], [ %inc, %while.end ]
  %s.012 = phi i32 [ 0, %entry ], [ %add, %while.end ]
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %2 = load i32, ptr @count, align 4, !tbaa !9
  %cmp211 = icmp eq i32 %2, 0
  br i1 %cmp211, label %while.body, label %while.end

while.body:                                       ; preds = %for.body, %while.body
  %call4 = tail call i32 @pthread_cond_wait(ptr noundef nonnull @notempty, ptr noundef nonnull @m) #5
  %3 = load i32, ptr @count, align 4, !tbaa !9
  %cmp2 = icmp eq i32 %3, 0
  br i1 %cmp2, label %while.body, label %while.end, !llvm.loop !15

while.end:                                        ; preds = %while.body, %for.body
  %.lcssa = phi i32 [ %2, %for.body ], [ %3, %while.body ]
  %sub = add nsw i32 %.lcssa, -1
  store i32 %sub, ptr @count, align 4, !tbaa !9
  %idxprom = sext i32 %sub to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr @buf, i64 %idxprom
  %4 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %add = add nsw i32 %4, %s.012
  %call5 = tail call i32 @pthread_cond_signal(ptr noundef nonnull @notfull) #5
  %call6 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %inc = add nuw nsw i32 %i.013, 1
  %exitcond.not = icmp eq i32 %inc, 3
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !16
}

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @producer(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  br label %for.body

for.cond.cleanup:                                 ; preds = %while.end
  ret ptr null

for.body:                                         ; preds = %entry, %while.end
  %i.011 = phi i32 [ 1, %entry ], [ %inc, %while.end ]
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #5
  %1 = load i32, ptr @count, align 4, !tbaa !9
  %cmp210 = icmp eq i32 %1, 2
  br i1 %cmp210, label %while.body, label %while.end

while.body:                                       ; preds = %for.body, %while.body
  %call4 = tail call i32 @pthread_cond_wait(ptr noundef nonnull @notfull, ptr noundef nonnull @m) #5
  %2 = load i32, ptr @count, align 4, !tbaa !9
  %cmp2 = icmp eq i32 %2, 2
  br i1 %cmp2, label %while.body, label %while.end, !llvm.loop !17

while.end:                                        ; preds = %while.body, %for.body
  %.lcssa = phi i32 [ %1, %for.body ], [ %2, %while.body ]
  %add = add nsw i32 %i.011, %conv
  %idxprom = sext i32 %.lcssa to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr @buf, i64 %idxprom
  store i32 %add, ptr %arrayidx, align 4, !tbaa !9
  %add5 = add nsw i32 %.lcssa, 1
  store i32 %add5, ptr @count, align 4, !tbaa !9
  %call6 = tail call i32 @pthread_cond_signal(ptr noundef nonnull @notempty) #5
  %call7 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #5
  %inc = add nuw nsw i32 %i.011, 1
  %exitcond.not = icmp eq i32 %inc, 4
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !18
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #4

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_wait(ptr noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_cond_signal(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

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
!10 = !{!11, !11, i64 0}
!11 = !{!"long", !7, i64 0}
!12 = distinct !{!12, !13, !14}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{!"llvm.loop.unroll.disable"}
!15 = distinct !{!15, !13, !14}
!16 = distinct !{!16, !13, !14}
!17 = distinct !{!17, !13, !14}
!18 = distinct !{!18, !13, !14}
