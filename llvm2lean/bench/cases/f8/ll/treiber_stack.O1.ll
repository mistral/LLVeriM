; ModuleID = 'src/treiber_stack.c'
source_filename = "src/treiber_stack.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@s0 = dso_local local_unnamed_addr global i32 0, align 4
@s1 = dso_local local_unnamed_addr global i32 0, align 4
@top = dso_local global ptr null, align 8

; Function Attrs: nounwind uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic ptr, ptr @top acquire, align 8
  %tobool.old.not.i = icmp eq ptr %0, null
  br i1 %tobool.old.not.i, label %pop.exit, label %land.rhs.i

land.rhs.i:                                       ; preds = %entry, %land.rhs.i
  %old.0.i = phi ptr [ %4, %land.rhs.i ], [ %0, %entry ]
  %next.i = getelementptr inbounds nuw i8, ptr %old.0.i, i64 8
  %1 = load ptr, ptr %next.i, align 8, !tbaa !9
  %2 = cmpxchg weak ptr @top, ptr %old.0.i, ptr %1 acquire acquire, align 8
  %3 = extractvalue { ptr, i1 } %2, 1
  %4 = extractvalue { ptr, i1 } %2, 0
  %tobool.i = icmp eq ptr %4, null
  %or.cond.not.i = select i1 %3, i1 true, i1 %tobool.i
  br i1 %or.cond.not.i, label %pop.exit, label %land.rhs.i, !llvm.loop !13

pop.exit:                                         ; preds = %land.rhs.i, %entry
  %old.2.i = phi ptr [ null, %entry ], [ %4, %land.rhs.i ]
  %tobool.not = icmp eq ptr %old.2.i, null
  br i1 %tobool.not, label %cond.end, label %cond.true

cond.true:                                        ; preds = %pop.exit
  %5 = load i32, ptr %old.2.i, align 8, !tbaa !16
  br label %cond.end

cond.end:                                         ; preds = %pop.exit, %cond.true
  %cond = phi i32 [ %5, %cond.true ], [ 0, %pop.exit ]
  store i32 %cond, ptr @s0, align 4, !tbaa !17
  %call.i = tail call noalias noundef dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #5
  store i32 3, ptr %call.i, align 8, !tbaa !16
  %next.i3 = getelementptr inbounds nuw i8, ptr %call.i, i64 8
  store ptr null, ptr %next.i3, align 8, !tbaa !9
  %6 = load atomic ptr, ptr @top monotonic, align 8
  br label %do.body.i

do.body.i:                                        ; preds = %do.body.i, %cond.end
  %old.0.i5 = phi ptr [ %6, %cond.end ], [ %9, %do.body.i ]
  store ptr %old.0.i5, ptr %next.i3, align 8, !tbaa !9
  %7 = cmpxchg weak ptr @top, ptr %old.0.i5, ptr %call.i release monotonic, align 8
  %8 = extractvalue { ptr, i1 } %7, 1
  %9 = extractvalue { ptr, i1 } %7, 0
  br i1 %8, label %push.exit, label %do.body.i, !llvm.loop !18

push.exit:                                        ; preds = %do.body.i
  ret ptr null
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: norecurse nounwind uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %a) #2 {
entry:
  %0 = load atomic ptr, ptr @top acquire, align 8
  %tobool.old.not.i = icmp eq ptr %0, null
  br i1 %tobool.old.not.i, label %pop.exit, label %land.rhs.i

land.rhs.i:                                       ; preds = %entry, %land.rhs.i
  %old.0.i = phi ptr [ %4, %land.rhs.i ], [ %0, %entry ]
  %next.i = getelementptr inbounds nuw i8, ptr %old.0.i, i64 8
  %1 = load ptr, ptr %next.i, align 8, !tbaa !9
  %2 = cmpxchg weak ptr @top, ptr %old.0.i, ptr %1 acquire acquire, align 8
  %3 = extractvalue { ptr, i1 } %2, 1
  %4 = extractvalue { ptr, i1 } %2, 0
  %tobool.i = icmp eq ptr %4, null
  %or.cond.not.i = select i1 %3, i1 true, i1 %tobool.i
  br i1 %or.cond.not.i, label %pop.exit, label %land.rhs.i, !llvm.loop !13

pop.exit:                                         ; preds = %land.rhs.i, %entry
  %old.2.i = phi ptr [ null, %entry ], [ %4, %land.rhs.i ]
  %tobool.not = icmp eq ptr %old.2.i, null
  br i1 %tobool.not, label %cond.end, label %cond.true

cond.true:                                        ; preds = %pop.exit
  %5 = load i32, ptr %old.2.i, align 8, !tbaa !16
  br label %cond.end

cond.end:                                         ; preds = %pop.exit, %cond.true
  %cond = phi i32 [ %5, %cond.true ], [ 0, %pop.exit ]
  store i32 %cond, ptr @s1, align 4, !tbaa !17
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call.i = tail call noalias noundef dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #5
  store i32 1, ptr %call.i, align 8, !tbaa !16
  %next.i = getelementptr inbounds nuw i8, ptr %call.i, i64 8
  store ptr null, ptr %next.i, align 8, !tbaa !9
  %0 = load atomic ptr, ptr @top monotonic, align 8
  br label %do.body.i

do.body.i:                                        ; preds = %do.body.i, %entry
  %old.0.i = phi ptr [ %0, %entry ], [ %3, %do.body.i ]
  store ptr %old.0.i, ptr %next.i, align 8, !tbaa !9
  %1 = cmpxchg weak ptr @top, ptr %old.0.i, ptr %call.i release monotonic, align 8
  %2 = extractvalue { ptr, i1 } %1, 1
  %3 = extractvalue { ptr, i1 } %1, 0
  br i1 %2, label %push.exit, label %do.body.i, !llvm.loop !18

push.exit:                                        ; preds = %do.body.i
  %call.i10 = tail call noalias noundef dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #5
  store i32 2, ptr %call.i10, align 8, !tbaa !16
  %next.i11 = getelementptr inbounds nuw i8, ptr %call.i10, i64 8
  store ptr null, ptr %next.i11, align 8, !tbaa !9
  %4 = load atomic ptr, ptr @top monotonic, align 8
  br label %do.body.i13

do.body.i13:                                      ; preds = %do.body.i13, %push.exit
  %old.0.i14 = phi ptr [ %4, %push.exit ], [ %7, %do.body.i13 ]
  store ptr %old.0.i14, ptr %next.i11, align 8, !tbaa !9
  %5 = cmpxchg weak ptr @top, ptr %old.0.i14, ptr %call.i10 release monotonic, align 8
  %6 = extractvalue { ptr, i1 } %5, 1
  %7 = extractvalue { ptr, i1 } %5, 0
  br i1 %6, label %push.exit15, label %do.body.i13, !llvm.loop !18

push.exit15:                                      ; preds = %do.body.i13
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #6
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #6
  %call2 = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @t0, ptr noundef null) #6
  %call3 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @t1, ptr noundef null) #6
  %8 = load i64, ptr %a, align 8, !tbaa !19
  %call4 = call i32 @pthread_join(i64 noundef %8, ptr noundef null) #6
  %9 = load i64, ptr %b, align 8, !tbaa !19
  %call5 = call i32 @pthread_join(i64 noundef %9, ptr noundef null) #6
  %10 = load i32, ptr @s0, align 4, !tbaa !17
  %11 = load i32, ptr @s1, align 4, !tbaa !17
  %add = add nsw i32 %11, %10
  br label %while.cond

while.cond:                                       ; preds = %while.body, %push.exit15
  %sum.0 = phi i32 [ %add, %push.exit15 ], [ %add7, %while.body ]
  %12 = load atomic ptr, ptr @top acquire, align 8
  %tobool.old.not.i = icmp eq ptr %12, null
  br i1 %tobool.old.not.i, label %pop.exit, label %land.rhs.i

land.rhs.i:                                       ; preds = %while.cond, %land.rhs.i
  %old.0.i16 = phi ptr [ %16, %land.rhs.i ], [ %12, %while.cond ]
  %next.i17 = getelementptr inbounds nuw i8, ptr %old.0.i16, i64 8
  %13 = load ptr, ptr %next.i17, align 8, !tbaa !9
  %14 = cmpxchg weak ptr @top, ptr %old.0.i16, ptr %13 acquire acquire, align 8
  %15 = extractvalue { ptr, i1 } %14, 1
  %16 = extractvalue { ptr, i1 } %14, 0
  %tobool.i = icmp eq ptr %16, null
  %or.cond.not.i = select i1 %15, i1 true, i1 %tobool.i
  br i1 %or.cond.not.i, label %pop.exit, label %land.rhs.i, !llvm.loop !13

pop.exit:                                         ; preds = %land.rhs.i, %while.cond
  %old.2.i = phi ptr [ null, %while.cond ], [ %16, %land.rhs.i ]
  %tobool.not = icmp eq ptr %old.2.i, null
  br i1 %tobool.not, label %while.end, label %while.body

while.body:                                       ; preds = %pop.exit
  %17 = load i32, ptr %old.2.i, align 8, !tbaa !16
  %add7 = add nsw i32 %17, %sum.0
  br label %while.cond, !llvm.loop !21

while.end:                                        ; preds = %pop.exit
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #6
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #6
  ret i32 %sum.0
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #4

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { allocsize(0) }
attributes #6 = { nounwind }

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
!9 = !{!10, !11, i64 8}
!10 = !{!"node", !6, i64 0, !11, i64 8}
!11 = !{!"p1 _ZTS4node", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = distinct !{!13, !14, !15}
!14 = !{!"llvm.loop.mustprogress"}
!15 = !{!"llvm.loop.unroll.disable"}
!16 = !{!10, !6, i64 0}
!17 = !{!6, !6, i64 0}
!18 = distinct !{!18, !14, !15}
!19 = !{!20, !20, i64 0}
!20 = !{!"long", !7, i64 0}
!21 = distinct !{!21, !14, !15}
