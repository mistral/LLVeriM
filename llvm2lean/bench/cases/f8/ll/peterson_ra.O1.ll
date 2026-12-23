; ModuleID = 'src/peterson_ra.c'
source_filename = "src/peterson_ra.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag0 = dso_local local_unnamed_addr global i32 0, align 4
@turn = dso_local local_unnamed_addr global i32 0, align 4
@flag1 = dso_local local_unnamed_addr global i32 0, align 4
@count = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: norecurse nounwind uwtable
define dso_local noalias noundef ptr @p0(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @flag0 release, align 4
  store atomic i32 1, ptr @turn release, align 4
  br label %while.cond

while.cond:                                       ; preds = %land.rhs, %entry
  %0 = load atomic i32, ptr @flag1 acquire, align 4
  %tobool.not = icmp eq i32 %0, 0
  br i1 %tobool.not, label %while.end, label %land.rhs

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn acquire, align 4
  %cmp = icmp eq i32 %1, 1
  br i1 %cmp, label %while.cond, label %while.end, !llvm.loop !9

while.end:                                        ; preds = %while.cond, %land.rhs
  %2 = load i32, ptr @count, align 4, !tbaa !12
  %inc = add nsw i32 %2, 1
  store i32 %inc, ptr @count, align 4, !tbaa !12
  store atomic i32 0, ptr @flag0 release, align 4
  ret ptr null
}

; Function Attrs: norecurse nounwind uwtable
define dso_local noalias noundef ptr @p1(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @flag1 release, align 4
  store atomic i32 0, ptr @turn release, align 4
  br label %while.cond

while.cond:                                       ; preds = %land.rhs, %entry
  %0 = load atomic i32, ptr @flag0 acquire, align 4
  %tobool.not = icmp eq i32 %0, 0
  br i1 %tobool.not, label %while.end, label %land.rhs

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn acquire, align 4
  %cmp = icmp eq i32 %1, 0
  br i1 %cmp, label %while.cond, label %while.end, !llvm.loop !13

while.end:                                        ; preds = %while.cond, %land.rhs
  %2 = load i32, ptr @count, align 4, !tbaa !12
  %inc = add nsw i32 %2, 1
  store i32 %inc, ptr @count, align 4, !tbaa !12
  store atomic i32 0, ptr @flag1 release, align 4
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @p0, ptr noundef null) #4
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @p1, ptr noundef null) #4
  %0 = load i64, ptr %a, align 8, !tbaa !14
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !14
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i32, ptr @count, align 4, !tbaa !12
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }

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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = !{!6, !6, i64 0}
!13 = distinct !{!13, !10, !11}
!14 = !{!15, !15, i64 0}
!15 = !{!"long", !7, i64 0}
