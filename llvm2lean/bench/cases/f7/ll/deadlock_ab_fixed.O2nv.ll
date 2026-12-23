; ModuleID = 'src/deadlock_ab_fixed.c'
source_filename = "src/deadlock_ab_fixed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local local_unnamed_addr global i32 0, align 4
@a = internal global { [40 x i8] } zeroinitializer, align 8
@b = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %u = alloca i64, align 8
  %v = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %u) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #4
  %call.i = call i32 @pthread_create(ptr noundef nonnull %u, ptr noundef null, ptr noundef nonnull @t1, ptr noundef null) #4
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #5
  unreachable

create_thread.exit:                               ; preds = %entry
  %call.i2 = call i32 @pthread_create(ptr noundef nonnull %v, ptr noundef null, ptr noundef nonnull @t2, ptr noundef null) #4
  %cmp.not.i3 = icmp eq i32 %call.i2, 0
  br i1 %cmp.not.i3, label %create_thread.exit5, label %if.then.i4

if.then.i4:                                       ; preds = %create_thread.exit
  call void @abort() #5
  unreachable

create_thread.exit5:                              ; preds = %create_thread.exit
  %0 = load i64, ptr %u, align 8, !tbaa !9
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %v, align 8, !tbaa !9
  %call1 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i32, ptr @x, align 4, !tbaa !11
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %u) #4
  ret i32 %2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @t1(ptr nofree readnone captures(none) %p) #0 {
entry:
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @a) #4
  %call1 = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @b) #4
  %0 = load i32, ptr @x, align 4, !tbaa !11
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4, !tbaa !11
  %call2 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @b) #4
  %call3 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @a) #4
  ret ptr null
}

; Function Attrs: nounwind uwtable
define internal noalias noundef ptr @t2(ptr nofree readnone captures(none) %p) #0 {
entry:
  %call = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @a) #4
  %call1 = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @b) #4
  %0 = load i32, ptr @x, align 4, !tbaa !11
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4, !tbaa !11
  %call2 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @b) #4
  %call3 = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @a) #4
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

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
