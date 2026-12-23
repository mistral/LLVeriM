; ModuleID = 'src/linked_list.c'
source_filename = "src/linked_list.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  br label %for.body

while.body.i:                                     ; preds = %push.exit, %while.body.i
  %h.addr.08.i = phi ptr [ %0, %while.body.i ], [ %call.i, %push.exit ]
  %r.07.i = phi ptr [ %h.addr.08.i, %while.body.i ], [ null, %push.exit ]
  %next.i = getelementptr inbounds nuw i8, ptr %h.addr.08.i, i64 8
  %0 = load ptr, ptr %next.i, align 8, !tbaa !9
  store ptr %r.07.i, ptr %next.i, align 8, !tbaa !9
  %tobool.not.i = icmp eq ptr %0, null
  br i1 %tobool.not.i, label %reverse.exit, label %while.body.i, !llvm.loop !13

reverse.exit:                                     ; preds = %while.body.i
  %1 = load i32, ptr %h.addr.08.i, align 8, !tbaa !16
  br label %while.body

for.body:                                         ; preds = %entry, %push.exit
  %h.048 = phi ptr [ null, %entry ], [ %call.i, %push.exit ]
  %i.047 = phi i32 [ 1, %entry ], [ %inc, %push.exit ]
  %call.i = tail call dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #6
  %tobool.not.i44 = icmp eq ptr %call.i, null
  br i1 %tobool.not.i44, label %if.then.i, label %push.exit

if.then.i:                                        ; preds = %for.body
  tail call void @abort() #7
  unreachable

push.exit:                                        ; preds = %for.body
  %mul = mul nuw nsw i32 %i.047, 3
  store i32 %mul, ptr %call.i, align 8, !tbaa !16
  %next.i45 = getelementptr inbounds nuw i8, ptr %call.i, i64 8
  store ptr %h.048, ptr %next.i45, align 8, !tbaa !9
  %inc = add nuw nsw i32 %i.047, 1
  %exitcond.not = icmp eq i32 %inc, 21
  br i1 %exitcond.not, label %while.body.i, label %for.body, !llvm.loop !17

while.body:                                       ; preds = %reverse.exit, %while.body
  %h.150 = phi ptr [ %h.addr.08.i, %reverse.exit ], [ %2, %while.body ]
  %sum.049 = phi i32 [ 0, %reverse.exit ], [ %add, %while.body ]
  %next = getelementptr inbounds nuw i8, ptr %h.150, i64 8
  %2 = load ptr, ptr %next, align 8, !tbaa !9
  %3 = load i32, ptr %h.150, align 8, !tbaa !16
  %add = add nsw i32 %3, %sum.049
  tail call void @free(ptr noundef %h.150)
  %tobool.not = icmp eq ptr %2, null
  br i1 %tobool.not, label %while.end, label %while.body, !llvm.loop !18

while.end:                                        ; preds = %while.body
  %call3 = tail call dereferenceable_or_null(64) ptr @calloc(i64 noundef 16, i64 noundef 4) #8
  %tobool4.not = icmp eq ptr %call3, null
  br i1 %tobool4.not, label %if.then, label %for.body9

if.then:                                          ; preds = %while.end
  tail call void @abort() #7
  unreachable

for.body9:                                        ; preds = %while.end, %for.body9
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body9 ], [ 0, %while.end ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %call3, i64 %indvars.iv
  %4 = trunc nuw nsw i64 %indvars.iv to i32
  store i32 %4, ptr %arrayidx, align 4, !tbaa !19
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 3
  %cmp7 = icmp samesign ult i64 %indvars.iv, 13
  br i1 %cmp7, label %for.body9, label %for.body17, !llvm.loop !20

for.cond.cleanup16:                               ; preds = %for.body17
  tail call void @free(ptr noundef %call3)
  %call24 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %1, i32 noundef %add, i32 noundef %add20)
  %and = and i32 %add, 127
  ret i32 %and

for.body17:                                       ; preds = %for.body9, %for.body17
  %indvars.iv56 = phi i64 [ %indvars.iv.next57, %for.body17 ], [ 0, %for.body9 ]
  %s2.052 = phi i32 [ %add20, %for.body17 ], [ 0, %for.body9 ]
  %arrayidx19 = getelementptr inbounds nuw [4 x i8], ptr %call3, i64 %indvars.iv56
  %5 = load i32, ptr %arrayidx19, align 4, !tbaa !19
  %add20 = add nsw i32 %5, %s2.052
  %indvars.iv.next57 = add nuw nsw i64 %indvars.iv56, 1
  %exitcond59.not = icmp eq i64 %indvars.iv.next57, 16
  br i1 %exitcond59.not, label %for.cond.cleanup16, label %for.body17, !llvm.loop !21
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #1

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @calloc(i64 noundef, i64 noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #5

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { allocsize(0) }
attributes #7 = { noreturn nounwind }
attributes #8 = { allocsize(0,1) }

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
!10 = !{!"Node", !6, i64 0, !11, i64 8}
!11 = !{!"p1 _ZTS4Node", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = distinct !{!13, !14, !15}
!14 = !{!"llvm.loop.mustprogress"}
!15 = !{!"llvm.loop.unroll.disable"}
!16 = !{!10, !6, i64 0}
!17 = distinct !{!17, !14, !15}
!18 = distinct !{!18, !14, !15}
!19 = !{!6, !6, i64 0}
!20 = distinct !{!20, !14, !15}
!21 = distinct !{!21, !14, !15}
