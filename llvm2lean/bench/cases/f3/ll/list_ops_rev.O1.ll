; ModuleID = 'src/list_ops_rev.c'
source_filename = "src/list_ops_rev.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local nonnull ptr @push(ptr noundef %h, i32 noundef %v) local_unnamed_addr #0 {
entry:
  %call = tail call dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #11
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  tail call void @abort() #12
  unreachable

if.end:                                           ; preds = %entry
  store i32 %v, ptr %call, align 8, !tbaa !9
  %next = getelementptr inbounds nuw i8, ptr %call, i64 8
  store ptr %h, ptr %next, align 8, !tbaa !13
  ret ptr %call
}

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #1

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #2

; Function Attrs: nofree noinline nounwind uwtable
define dso_local ptr @build(i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp.not4 = icmp slt i32 %n, 1
  br i1 %cmp.not4, label %for.cond.cleanup, label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %h.0.lcssa = phi ptr [ null, %entry ], [ %call, %for.body ]
  ret ptr %h.0.lcssa

for.body:                                         ; preds = %entry, %for.body
  %i.06 = phi i32 [ %inc, %for.body ], [ 1, %entry ]
  %h.05 = phi ptr [ %call, %for.body ], [ null, %entry ]
  %mul = mul nuw nsw i32 %i.06, 3
  %call = tail call ptr @push(ptr noundef %h.05, i32 noundef %mul)
  %inc = add nuw i32 %i.06, 1
  %exitcond.not = icmp eq i32 %i.06, %n
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !14
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(readwrite, inaccessiblemem: none, target_mem: none) uwtable
define dso_local ptr @reverse(ptr noundef %h) local_unnamed_addr #3 {
entry:
  %tobool.not9 = icmp eq ptr %h, null
  br i1 %tobool.not9, label %while.end, label %land.rhs.preheader

land.rhs.preheader:                               ; preds = %entry
  %next13 = getelementptr inbounds nuw i8, ptr %h, i64 8
  %0 = load ptr, ptr %next13, align 8, !tbaa !13
  %tobool1.not14 = icmp eq ptr %0, null
  br i1 %tobool1.not14, label %while.end, label %while.body

while.body:                                       ; preds = %land.rhs.preheader, %while.body
  %1 = phi ptr [ %2, %while.body ], [ %0, %land.rhs.preheader ]
  %next17 = phi ptr [ %next, %while.body ], [ %next13, %land.rhs.preheader ]
  %r.01016 = phi ptr [ %h.addr.01115, %while.body ], [ null, %land.rhs.preheader ]
  %h.addr.01115 = phi ptr [ %1, %while.body ], [ %h, %land.rhs.preheader ]
  store ptr %r.01016, ptr %next17, align 8, !tbaa !13
  %next = getelementptr inbounds nuw i8, ptr %1, i64 8
  %2 = load ptr, ptr %next, align 8, !tbaa !13
  %tobool1.not = icmp eq ptr %2, null
  br i1 %tobool1.not, label %while.end, label %while.body

while.end:                                        ; preds = %while.body, %land.rhs.preheader, %entry
  %r.0.lcssa = phi ptr [ null, %entry ], [ null, %land.rhs.preheader ], [ %h.addr.01115, %while.body ]
  ret ptr %r.0.lcssa
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @length(ptr nofree noundef readonly captures(address_is_null) %h) local_unnamed_addr #4 {
entry:
  %tobool.not3 = icmp eq ptr %h, null
  br i1 %tobool.not3, label %for.end, label %for.body

for.body:                                         ; preds = %entry, %for.body
  %k.05 = phi i32 [ %inc, %for.body ], [ 0, %entry ]
  %h.addr.04 = phi ptr [ %0, %for.body ], [ %h, %entry ]
  %inc = add nuw nsw i32 %k.05, 1
  %next = getelementptr inbounds nuw i8, ptr %h.addr.04, i64 8
  %0 = load ptr, ptr %next, align 8, !tbaa !13
  %tobool.not = icmp eq ptr %0, null
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !17

for.end:                                          ; preds = %for.body, %entry
  %k.0.lcssa = phi i32 [ 0, %entry ], [ %inc, %for.body ]
  ret i32 %k.0.lcssa
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @sum(ptr nofree noundef readonly captures(address_is_null) %h) local_unnamed_addr #4 {
entry:
  %tobool.not4 = icmp eq ptr %h, null
  br i1 %tobool.not4, label %for.end, label %for.body

for.body:                                         ; preds = %entry, %for.body
  %s.06 = phi i32 [ %add, %for.body ], [ 0, %entry ]
  %h.addr.05 = phi ptr [ %1, %for.body ], [ %h, %entry ]
  %0 = load i32, ptr %h.addr.05, align 8, !tbaa !9
  %add = add nsw i32 %0, %s.06
  %next = getelementptr inbounds nuw i8, ptr %h.addr.05, i64 8
  %1 = load ptr, ptr %next, align 8, !tbaa !13
  %tobool.not = icmp eq ptr %1, null
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !18

for.end:                                          ; preds = %for.body, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ]
  ret i32 %s.0.lcssa
}

; Function Attrs: noinline nounwind memory(readwrite, target_mem: none) uwtable
define dso_local void @free_all(ptr noundef captures(address_is_null) %h) local_unnamed_addr #5 {
entry:
  %tobool.not3 = icmp eq ptr %h, null
  br i1 %tobool.not3, label %while.end, label %while.body

while.body:                                       ; preds = %entry, %while.body
  %h.addr.04 = phi ptr [ %0, %while.body ], [ %h, %entry ]
  %next = getelementptr inbounds nuw i8, ptr %h.addr.04, i64 8
  %0 = load ptr, ptr %next, align 8, !tbaa !13
  tail call void @free(ptr noundef %h.addr.04)
  %tobool.not = icmp eq ptr %0, null
  br i1 %tobool.not, label %while.end, label %while.body, !llvm.loop !19

while.end:                                        ; preds = %while.body, %entry
  ret void
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #6

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @calloc_sum(i32 noundef %n) local_unnamed_addr #7 {
entry:
  %conv = sext i32 %n to i64
  %call = tail call ptr @calloc(i64 noundef %conv, i64 noundef 4) #13
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %for.cond.preheader

for.cond.preheader:                               ; preds = %entry
  %cmp24 = icmp sgt i32 %n, 0
  br i1 %cmp24, label %for.body.preheader, label %for.cond3.preheader

for.body.preheader:                               ; preds = %for.cond.preheader
  %0 = zext nneg i32 %n to i64
  br label %for.body

if.then:                                          ; preds = %entry
  tail call void @abort() #12
  unreachable

for.cond3.preheader:                              ; preds = %for.body, %for.cond.preheader
  %cmp426 = icmp sgt i32 %n, 0
  br i1 %cmp426, label %for.body7.preheader, label %for.cond.cleanup6

for.body7.preheader:                              ; preds = %for.cond3.preheader
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body7

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv
  %1 = trunc nuw nsw i64 %indvars.iv to i32
  store i32 %1, ptr %arrayidx, align 4, !tbaa !20
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 3
  %cmp = icmp samesign ult i64 %indvars.iv.next, %0
  br i1 %cmp, label %for.body, label %for.cond3.preheader, !llvm.loop !21

for.cond.cleanup6:                                ; preds = %for.body7, %for.cond3.preheader
  %s.0.lcssa = phi i32 [ 0, %for.cond3.preheader ], [ %add10, %for.body7 ]
  tail call void @free(ptr noundef %call)
  ret i32 %s.0.lcssa

for.body7:                                        ; preds = %for.body7.preheader, %for.body7
  %indvars.iv30 = phi i64 [ 0, %for.body7.preheader ], [ %indvars.iv.next31, %for.body7 ]
  %s.027 = phi i32 [ 0, %for.body7.preheader ], [ %add10, %for.body7 ]
  %arrayidx9 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv30
  %2 = load i32, ptr %arrayidx9, align 4, !tbaa !20
  %add10 = add nsw i32 %2, %s.027
  %indvars.iv.next31 = add nuw nsw i64 %indvars.iv30, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next31, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup6, label %for.body7, !llvm.loop !22
}

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @calloc(i64 noundef, i64 noundef) local_unnamed_addr #8

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #9 {
entry:
  %call = tail call ptr @build(i32 noundef 20)
  %call1 = tail call ptr @reverse(ptr noundef %call)
  %0 = load i32, ptr %call1, align 8, !tbaa !9
  %call2 = tail call i32 @length(ptr noundef nonnull %call1)
  %call3 = tail call i32 @sum(ptr noundef nonnull %call1)
  tail call void @free_all(ptr noundef nonnull %call1)
  %call4 = tail call i32 @calloc_sum(i32 noundef 16)
  %call5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %0, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4)
  %and = and i32 %call3, 127
  ret i32 %and
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #10

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree noinline norecurse nosync nounwind memory(readwrite, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noinline nounwind memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { mustprogress nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #9 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #11 = { allocsize(0) }
attributes #12 = { noreturn nounwind }
attributes #13 = { allocsize(0,1) }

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
!10 = !{!"Node", !6, i64 0, !11, i64 8}
!11 = !{!"p1 _ZTS4Node", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!10, !11, i64 8}
!14 = distinct !{!14, !15, !16}
!15 = !{!"llvm.loop.mustprogress"}
!16 = !{!"llvm.loop.unroll.disable"}
!17 = distinct !{!17, !15, !16}
!18 = distinct !{!18, !15, !16}
!19 = distinct !{!19, !15, !16}
!20 = !{!6, !6, i64 0}
!21 = distinct !{!21, !15, !16}
!22 = distinct !{!22, !15, !16}
