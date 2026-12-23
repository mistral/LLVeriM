; ModuleID = 'src/barrier_pthread.c'
source_filename = "src/barrier_pthread.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_barrier_t = type { i64, [24 x i8] }

@bar = internal global %union.pthread_barrier_t zeroinitializer, align 8
@seen = internal unnamed_addr global [2 x i32] zeroinitializer, align 4
@slot = internal unnamed_addr global [2 x i32] zeroinitializer, align 4

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  %call = tail call i32 @pthread_barrier_init(ptr noundef nonnull @bar, ptr noundef null, i32 noundef 2) #4
  %call.i = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @worker, ptr noundef null) #4
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #5
  unreachable

create_thread.exit:                               ; preds = %entry
  %call.i4 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @worker, ptr noundef nonnull inttoptr (i64 1 to ptr)) #4
  %cmp.not.i5 = icmp eq i32 %call.i4, 0
  br i1 %cmp.not.i5, label %create_thread.exit7, label %if.then.i6

if.then.i6:                                       ; preds = %create_thread.exit
  call void @abort() #5
  unreachable

create_thread.exit7:                              ; preds = %create_thread.exit
  %0 = load i64, ptr %a, align 8, !tbaa !9
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !9
  %call2 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %call3 = call i32 @pthread_barrier_destroy(ptr noundef nonnull @bar) #4
  %2 = load i32, ptr @seen, align 4, !tbaa !11
  %mul = mul nsw i32 %2, 10
  %3 = load i32, ptr getelementptr inbounds nuw (i8, ptr @seen, i64 4), align 4, !tbaa !11
  %add = add nsw i32 %mul, %3
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %add
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

declare i32 @pthread_barrier_init(ptr noundef, ptr noundef, i32 noundef) local_unnamed_addr #2

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @worker(ptr noundef %p) #0 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  %add = add nsw i32 %conv, 1
  %sext = shl i64 %0, 32
  %idxprom = ashr exact i64 %sext, 32
  %arrayidx = getelementptr inbounds [4 x i8], ptr @slot, i64 %idxprom
  store i32 %add, ptr %arrayidx, align 4, !tbaa !11
  %call = tail call i32 @pthread_barrier_wait(ptr noundef nonnull @bar) #4
  %sext8 = sub i64 4294967296, %sext
  %1 = ashr exact i64 %sext8, 30
  %arrayidx2 = getelementptr inbounds i8, ptr @slot, i64 %1
  %2 = load i32, ptr %arrayidx2, align 4, !tbaa !11
  %arrayidx4 = getelementptr inbounds [4 x i8], ptr @seen, i64 %idxprom
  store i32 %2, ptr %arrayidx4, align 4, !tbaa !11
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_barrier_destroy(ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

declare i32 @pthread_barrier_wait(ptr noundef) local_unnamed_addr #2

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
!11 = !{!6, !6, i64 0}
