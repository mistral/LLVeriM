; ModuleID = 'src/dcl_relaxed.c'
source_filename = "src/dcl_relaxed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%union.pthread_mutex_t = type { i64, [32 x i8] }

@r0 = dso_local local_unnamed_addr global i32 0, align 4
@r1 = dso_local local_unnamed_addr global i32 0, align 4
@inst = dso_local local_unnamed_addr global ptr null, align 8
@m = dso_local global %union.pthread_mutex_t zeroinitializer, align 8

; Function Attrs: nounwind uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %x) #0 {
entry:
  %0 = load atomic ptr, ptr @inst monotonic, align 8
  %tobool.not.i = icmp eq ptr %0, null
  br i1 %tobool.not.i, label %if.then.i, label %get.exit

if.then.i:                                        ; preds = %entry
  %call.i = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #4
  %1 = load atomic ptr, ptr @inst monotonic, align 8
  %tobool2.not.i = icmp eq ptr %1, null
  br i1 %tobool2.not.i, label %if.then3.i, label %if.end.i

if.then3.i:                                       ; preds = %if.then.i
  %call4.i = tail call dereferenceable_or_null(4) ptr @malloc(i64 noundef 4) #5
  store i32 42, ptr %call4.i, align 4, !tbaa !9
  store atomic ptr %call4.i, ptr @inst monotonic, align 8
  br label %if.end.i

if.end.i:                                         ; preds = %if.then3.i, %if.then.i
  %p.0.i = phi ptr [ %1, %if.then.i ], [ %call4.i, %if.then3.i ]
  %call5.i = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #4
  br label %get.exit

get.exit:                                         ; preds = %entry, %if.end.i
  %p.1.i = phi ptr [ %0, %entry ], [ %p.0.i, %if.end.i ]
  %2 = load i32, ptr %p.1.i, align 4, !tbaa !9
  store i32 %2, ptr @r0, align 4, !tbaa !11
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %x) #0 {
entry:
  %0 = load atomic ptr, ptr @inst monotonic, align 8
  %tobool.not.i = icmp eq ptr %0, null
  br i1 %tobool.not.i, label %if.then.i, label %get.exit

if.then.i:                                        ; preds = %entry
  %call.i = tail call i32 @pthread_mutex_lock(ptr noundef nonnull @m) #4
  %1 = load atomic ptr, ptr @inst monotonic, align 8
  %tobool2.not.i = icmp eq ptr %1, null
  br i1 %tobool2.not.i, label %if.then3.i, label %if.end.i

if.then3.i:                                       ; preds = %if.then.i
  %call4.i = tail call dereferenceable_or_null(4) ptr @malloc(i64 noundef 4) #5
  store i32 42, ptr %call4.i, align 4, !tbaa !9
  store atomic ptr %call4.i, ptr @inst monotonic, align 8
  br label %if.end.i

if.end.i:                                         ; preds = %if.then3.i, %if.then.i
  %p.0.i = phi ptr [ %1, %if.then.i ], [ %call4.i, %if.then3.i ]
  %call5.i = tail call i32 @pthread_mutex_unlock(ptr noundef nonnull @m) #4
  br label %get.exit

get.exit:                                         ; preds = %entry, %if.end.i
  %p.1.i = phi ptr [ %0, %entry ], [ %p.0.i, %if.end.i ]
  %2 = load i32, ptr %p.1.i, align 4, !tbaa !9
  store i32 %2, ptr @r1, align 4, !tbaa !11
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @t0, ptr noundef null) #4
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @t1, ptr noundef null) #4
  %0 = load i64, ptr %a, align 8, !tbaa !12
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !12
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i32, ptr @r0, align 4, !tbaa !11
  %3 = load i32, ptr @r1, align 4, !tbaa !11
  %add = add nsw i32 %3, %2
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %add
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_mutex_lock(ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #3

declare i32 @pthread_mutex_unlock(ptr noundef) local_unnamed_addr #2

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { allocsize(0) }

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
!9 = !{!10, !6, i64 0}
!10 = !{!"S", !6, i64 0}
!11 = !{!6, !6, i64 0}
!12 = !{!13, !13, i64 0}
!13 = !{!"long", !7, i64 0}
