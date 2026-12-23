; ModuleID = 'src/spinlock_rlx.c'
source_filename = "src/spinlock_rlx.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@count = dso_local local_unnamed_addr global i32 0, align 4
@lk = dso_local global i32 0, align 4

; Function Attrs: norecurse nounwind memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define dso_local noalias noundef ptr @worker(ptr nofree readnone captures(none) %a) #0 {
entry:
  %count.promoted = load i32, ptr @count, align 4, !tbaa !9
  %0 = atomicrmw xchg ptr @lk, i32 1 monotonic, align 4
  %tobool.not6.i = icmp eq i32 %0, 0
  br i1 %tobool.not6.i, label %lockit.exit, label %while.cond1.i

while.cond1.i:                                    ; preds = %entry, %while.cond1.i.backedge
  %1 = load atomic i32, ptr @lk monotonic, align 4
  %tobool3.not.i = icmp eq i32 %1, 0
  br i1 %tobool3.not.i, label %while.end.i, label %while.cond1.i.backedge

while.cond1.i.backedge:                           ; preds = %while.cond1.i, %while.end.i
  br label %while.cond1.i, !llvm.loop !10

while.end.i:                                      ; preds = %while.cond1.i
  %2 = atomicrmw xchg ptr @lk, i32 1 monotonic, align 4
  %tobool.not.i = icmp eq i32 %2, 0
  br i1 %tobool.not.i, label %lockit.exit, label %while.cond1.i.backedge

lockit.exit:                                      ; preds = %while.end.i, %entry
  store atomic i32 0, ptr @lk monotonic, align 4
  %3 = atomicrmw xchg ptr @lk, i32 1 monotonic, align 4
  %tobool.not6.i.1 = icmp eq i32 %3, 0
  br i1 %tobool.not6.i.1, label %lockit.exit.1, label %while.cond1.i.1

while.cond1.i.1:                                  ; preds = %lockit.exit, %while.cond1.i.1.backedge
  %4 = load atomic i32, ptr @lk monotonic, align 4
  %tobool3.not.i.1 = icmp eq i32 %4, 0
  br i1 %tobool3.not.i.1, label %while.end.i.1, label %while.cond1.i.1.backedge

while.cond1.i.1.backedge:                         ; preds = %while.cond1.i.1, %while.end.i.1
  br label %while.cond1.i.1, !llvm.loop !10

while.end.i.1:                                    ; preds = %while.cond1.i.1
  %5 = atomicrmw xchg ptr @lk, i32 1 monotonic, align 4
  %tobool.not.i.1 = icmp eq i32 %5, 0
  br i1 %tobool.not.i.1, label %lockit.exit.1, label %while.cond1.i.1.backedge

lockit.exit.1:                                    ; preds = %while.end.i.1, %lockit.exit
  store atomic i32 0, ptr @lk monotonic, align 4
  %6 = add i32 %count.promoted, 2
  store i32 %6, ptr @count, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @worker, ptr noundef null) #4
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @worker, ptr noundef null) #4
  %0 = load i64, ptr %a, align 8, !tbaa !12
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !12
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i32, ptr @count, align 4, !tbaa !9
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

attributes #0 = { norecurse nounwind memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!13, !13, i64 0}
!13 = !{!"long", !7, i64 0}
