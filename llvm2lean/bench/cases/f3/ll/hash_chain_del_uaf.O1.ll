; ModuleID = 'src/hash_chain_del_uaf.c'
source_filename = "src/hash_chain_del_uaf.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Map = type { [4 x ptr], i32 }

@.str = private unnamed_addr constant [28 x i8] c"%d %d %d %d %d %d %d %d %d\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local range(i32 0, 2) i32 @map_put(ptr nofree noundef captures(none) %m, i32 noundef %k, i32 noundef %v) local_unnamed_addr #0 {
entry:
  %rem.i = and i32 %k, 3
  %idxprom = zext nneg i32 %rem.i to i64
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %m, i64 %idxprom
  %e.025 = load ptr, ptr %arrayidx, align 8, !tbaa !9
  %tobool.not26 = icmp eq ptr %e.025, null
  br i1 %tobool.not26, label %for.end, label %for.body

for.body:                                         ; preds = %entry, %for.inc
  %e.027 = phi ptr [ %e.0, %for.inc ], [ %e.025, %entry ]
  %0 = load i32, ptr %e.027, align 8, !tbaa !12
  %cmp = icmp eq i32 %0, %k
  br i1 %cmp, label %if.then, label %for.inc

if.then:                                          ; preds = %for.body
  %val = getelementptr inbounds nuw i8, ptr %e.027, i64 4
  store i32 %v, ptr %val, align 4, !tbaa !14
  br label %cleanup10

for.inc:                                          ; preds = %for.body
  %next = getelementptr inbounds nuw i8, ptr %e.027, i64 8
  %e.0 = load ptr, ptr %next, align 8, !tbaa !9
  %tobool.not = icmp eq ptr %e.0, null
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !15

for.end:                                          ; preds = %for.inc, %entry
  %call2 = tail call dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #10
  %tobool3.not = icmp eq ptr %call2, null
  br i1 %tobool3.not, label %if.then4, label %if.end5

if.then4:                                         ; preds = %for.end
  tail call void @abort() #11
  unreachable

if.end5:                                          ; preds = %for.end
  store i32 %k, ptr %call2, align 8, !tbaa !12
  %val7 = getelementptr inbounds nuw i8, ptr %call2, i64 4
  store i32 %v, ptr %val7, align 4, !tbaa !14
  %1 = load ptr, ptr %arrayidx, align 8, !tbaa !9
  %next8 = getelementptr inbounds nuw i8, ptr %call2, i64 8
  store ptr %1, ptr %next8, align 8, !tbaa !18
  store ptr %call2, ptr %arrayidx, align 8, !tbaa !9
  %size = getelementptr inbounds nuw i8, ptr %m, i64 32
  %2 = load i32, ptr %size, align 8, !tbaa !19
  %inc = add nsw i32 %2, 1
  store i32 %inc, ptr %size, align 8, !tbaa !19
  br label %cleanup10

cleanup10:                                        ; preds = %if.then, %if.end5
  %retval.1 = phi i32 [ 1, %if.end5 ], [ 0, %if.then ]
  ret i32 %retval.1
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @map_get(ptr nofree noundef readonly captures(none) %m, i32 noundef %k, i32 noundef %dflt) local_unnamed_addr #4 {
entry:
  %rem.i = and i32 %k, 3
  %idxprom = zext nneg i32 %rem.i to i64
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %m, i64 %idxprom
  %e.06 = load ptr, ptr %arrayidx, align 8, !tbaa !9
  %tobool.not7 = icmp eq ptr %e.06, null
  br i1 %tobool.not7, label %cleanup, label %for.body

for.body:                                         ; preds = %entry, %for.inc
  %e.08 = phi ptr [ %e.0, %for.inc ], [ %e.06, %entry ]
  %0 = load i32, ptr %e.08, align 8, !tbaa !12
  %cmp = icmp eq i32 %0, %k
  br i1 %cmp, label %if.then, label %for.inc

if.then:                                          ; preds = %for.body
  %val = getelementptr inbounds nuw i8, ptr %e.08, i64 4
  %1 = load i32, ptr %val, align 4, !tbaa !14
  br label %cleanup

for.inc:                                          ; preds = %for.body
  %next = getelementptr inbounds nuw i8, ptr %e.08, i64 8
  %e.0 = load ptr, ptr %next, align 8, !tbaa !9
  %tobool.not = icmp eq ptr %e.0, null
  br i1 %tobool.not, label %cleanup, label %for.body, !llvm.loop !21

cleanup:                                          ; preds = %for.inc, %entry, %if.then
  %spec.select = phi i32 [ %1, %if.then ], [ %dflt, %entry ], [ %dflt, %for.inc ]
  ret i32 %spec.select
}

; Function Attrs: noinline nounwind memory(readwrite, target_mem: none) uwtable
define dso_local range(i32 0, 2) i32 @map_del(ptr nofree noundef captures(none) %m, i32 noundef %k) local_unnamed_addr #5 {
entry:
  %rem.i = and i32 %k, 3
  %idxprom = zext nneg i32 %rem.i to i64
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %m, i64 %idxprom
  %e.016 = load ptr, ptr %arrayidx, align 8, !tbaa !9
  %tobool.not17.not = icmp eq ptr %e.016, null
  br i1 %tobool.not17.not, label %cleanup, label %for.body.preheader

for.body.preheader:                               ; preds = %entry
  %0 = load i32, ptr %e.016, align 8, !tbaa !12
  %cmp25 = icmp eq i32 %0, %k
  br i1 %cmp25, label %if.then, label %for.inc

for.body:                                         ; preds = %for.inc
  %1 = load i32, ptr %e.0, align 8, !tbaa !12
  %cmp = icmp eq i32 %1, %k
  br i1 %cmp, label %if.then.loopexit, label %for.inc, !llvm.loop !22

if.then.loopexit:                                 ; preds = %for.body
  %next1.le = getelementptr inbounds nuw i8, ptr %e.01926, i64 8
  br label %if.then

if.then:                                          ; preds = %if.then.loopexit, %for.body.preheader
  %e.019.lcssa = phi ptr [ %e.016, %for.body.preheader ], [ %e.0, %if.then.loopexit ]
  %pp.018.lcssa = phi ptr [ %arrayidx, %for.body.preheader ], [ %next1.le, %if.then.loopexit ]
  tail call void @free(ptr noundef %e.019.lcssa)
  %next = getelementptr inbounds nuw i8, ptr %e.019.lcssa, i64 8
  %2 = load ptr, ptr %next, align 8, !tbaa !18
  store ptr %2, ptr %pp.018.lcssa, align 8, !tbaa !9
  %size = getelementptr inbounds nuw i8, ptr %m, i64 32
  %3 = load i32, ptr %size, align 8, !tbaa !19
  %dec = add nsw i32 %3, -1
  store i32 %dec, ptr %size, align 8, !tbaa !19
  br label %cleanup

for.inc:                                          ; preds = %for.body.preheader, %for.body
  %e.01926 = phi ptr [ %e.0, %for.body ], [ %e.016, %for.body.preheader ]
  %next1 = getelementptr inbounds nuw i8, ptr %e.01926, i64 8
  %e.0 = load ptr, ptr %next1, align 8, !tbaa !9
  %tobool.not.not = icmp eq ptr %e.0, null
  br i1 %tobool.not.not, label %cleanup, label %for.body, !llvm.loop !22

cleanup:                                          ; preds = %for.inc, %entry, %if.then
  %tobool.not13 = phi i32 [ 1, %if.then ], [ 0, %entry ], [ 0, %for.inc ]
  ret i32 %tobool.not13
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #6

; Function Attrs: noinline nounwind memory(readwrite, target_mem: none) uwtable
define dso_local void @map_clear(ptr nofree noundef captures(none) %m) local_unnamed_addr #5 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %while.end
  %size = getelementptr inbounds nuw i8, ptr %m, i64 32
  store i32 0, ptr %size, align 8, !tbaa !19
  ret void

for.body:                                         ; preds = %entry, %while.end
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %while.end ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %m, i64 %indvars.iv
  %0 = load ptr, ptr %arrayidx, align 8, !tbaa !9
  %tobool.not11 = icmp eq ptr %0, null
  br i1 %tobool.not11, label %while.end, label %while.body

while.body:                                       ; preds = %for.body, %while.body
  %e.012 = phi ptr [ %1, %while.body ], [ %0, %for.body ]
  %next = getelementptr inbounds nuw i8, ptr %e.012, i64 8
  %1 = load ptr, ptr %next, align 8, !tbaa !18
  tail call void @free(ptr noundef %e.012)
  %tobool.not = icmp eq ptr %1, null
  br i1 %tobool.not, label %while.end, label %while.body, !llvm.loop !23

while.end:                                        ; preds = %while.body, %for.body
  store ptr null, ptr %arrayidx, align 8, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 4
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !24
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #7 {
entry:
  %m = alloca %struct.Map, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %m) #12
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 8 dereferenceable(40) %m, i8 0, i64 40, i1 false)
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  %call1 = call i32 @map_put(ptr noundef nonnull %m, i32 noundef 5, i32 noundef 555)
  %call2 = call i32 @map_del(ptr noundef nonnull %m, i32 noundef 4)
  %call3 = call i32 @map_del(ptr noundef nonnull %m, i32 noundef 4)
  %call4 = call i32 @map_del(ptr noundef nonnull %m, i32 noundef 8)
  %call5 = call i32 @map_get(ptr noundef nonnull %m, i32 noundef 5, i32 noundef -1)
  %call6 = call i32 @map_get(ptr noundef nonnull %m, i32 noundef 4, i32 noundef -1)
  %call7 = call i32 @map_get(ptr noundef nonnull %m, i32 noundef 0, i32 noundef -1)
  %call8 = call i32 @map_get(ptr noundef nonnull %m, i32 noundef 11, i32 noundef -1)
  %size9 = getelementptr inbounds nuw i8, ptr %m, i64 32
  %0 = load i32, ptr %size9, align 8, !tbaa !19
  call void @map_clear(ptr noundef nonnull %m)
  %call10 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4, i32 noundef %call5, i32 noundef %call6, i32 noundef %call7, i32 noundef %call8, i32 noundef %0)
  %add = add nuw nsw i32 %call4, %call2
  %add11 = add i32 %add, %0
  call void @llvm.lifetime.end.p0(ptr nonnull %m) #12
  ret i32 %add11

for.body:                                         ; preds = %entry, %for.body
  %k.018 = phi i32 [ 0, %entry ], [ %inc, %for.body ]
  %mul = mul nuw nsw i32 %k.018, 10
  %call = call i32 @map_put(ptr noundef nonnull %m, i32 noundef %k.018, i32 noundef %mul)
  %inc = add nuw nsw i32 %k.018, 1
  %exitcond.not = icmp eq i32 %inc, 12
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !25
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #8

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #9

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noinline nounwind memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #9 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { allocsize(0) }
attributes #11 = { noreturn nounwind }
attributes #12 = { nounwind }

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
!10 = !{!"p1 _ZTS1E", !11, i64 0}
!11 = !{!"any pointer", !7, i64 0}
!12 = !{!13, !6, i64 0}
!13 = !{!"E", !6, i64 0, !6, i64 4, !10, i64 8}
!14 = !{!13, !6, i64 4}
!15 = distinct !{!15, !16, !17}
!16 = !{!"llvm.loop.mustprogress"}
!17 = !{!"llvm.loop.unroll.disable"}
!18 = !{!13, !10, i64 8}
!19 = !{!20, !6, i64 32}
!20 = !{!"Map", !7, i64 0, !6, i64 32}
!21 = distinct !{!21, !16, !17}
!22 = distinct !{!22, !16, !17}
!23 = distinct !{!23, !16, !17}
!24 = distinct !{!24, !16, !17}
!25 = distinct !{!25, !16, !17}
