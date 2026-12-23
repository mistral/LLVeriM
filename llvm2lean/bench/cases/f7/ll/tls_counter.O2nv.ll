; ModuleID = 'src/tls_counter.c'
source_filename = "src/tls_counter.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@out = internal unnamed_addr global [2 x i32] zeroinitializer, align 4
@tls = internal thread_local unnamed_addr global i32 0, align 4

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #6
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #6
  %0 = tail call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %.promoted.i = load i32, ptr %0, align 4, !tbaa !9
  %1 = add i32 %.promoted.i, 1
  store i32 %1, ptr %0, align 4, !tbaa !9
  %call.i = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @worker, ptr noundef null) #6
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #7
  unreachable

create_thread.exit:                               ; preds = %entry
  %call.i4 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @worker, ptr noundef nonnull inttoptr (i64 1 to ptr)) #6
  %cmp.not.i5 = icmp eq i32 %call.i4, 0
  br i1 %cmp.not.i5, label %create_thread.exit7, label %if.then.i6

if.then.i6:                                       ; preds = %create_thread.exit
  call void @abort() #7
  unreachable

create_thread.exit7:                              ; preds = %create_thread.exit
  %2 = load i64, ptr %a, align 8, !tbaa !10
  %call = call i32 @pthread_join(i64 noundef %2, ptr noundef null) #6
  %3 = load i64, ptr %b, align 8, !tbaa !10
  %call1 = call i32 @pthread_join(i64 noundef %3, ptr noundef null) #6
  %4 = load i32, ptr @out, align 4, !tbaa !9
  %mul = mul nsw i32 %4, 100
  %5 = load i32, ptr getelementptr inbounds nuw (i8, ptr @out, i64 4), align 4, !tbaa !9
  %mul2 = mul nsw i32 %5, 10
  %add = add nsw i32 %mul2, %mul
  %6 = load i32, ptr %0, align 4, !tbaa !9
  %add3 = add nsw i32 %add, %6
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #6
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #6
  ret i32 %add3
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define internal noalias noundef ptr @worker(ptr noundef %p) #2 {
entry:
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  %cmp2.i = icmp sgt i32 %conv, -2
  br i1 %cmp2.i, label %for.body.lr.ph.i, label %entry.bump.exit_crit_edge

entry.bump.exit_crit_edge:                        ; preds = %entry
  %.pre = tail call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  br label %bump.exit

for.body.lr.ph.i:                                 ; preds = %entry
  %add = add nsw i32 %conv, 2
  %1 = tail call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %.promoted.i = load i32, ptr %1, align 4, !tbaa !9
  %2 = add i32 %add, %.promoted.i
  store i32 %2, ptr %1, align 4, !tbaa !9
  br label %bump.exit

bump.exit:                                        ; preds = %entry.bump.exit_crit_edge, %for.body.lr.ph.i
  %.pre-phi = phi ptr [ %.pre, %entry.bump.exit_crit_edge ], [ %1, %for.body.lr.ph.i ]
  %3 = load i32, ptr %.pre-phi, align 4, !tbaa !9
  %sext = shl i64 %0, 32
  %4 = ashr exact i64 %sext, 30
  %arrayidx = getelementptr inbounds i8, ptr @out, i64 %4
  store i32 %3, ptr %arrayidx, align 4, !tbaa !9
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare nonnull ptr @llvm.threadlocal.address.p0(ptr nonnull) #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #5

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #5 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind }
attributes #7 = { noreturn nounwind }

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
