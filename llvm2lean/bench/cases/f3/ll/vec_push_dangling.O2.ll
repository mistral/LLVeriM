; ModuleID = 'src/vec_push_dangling.c'
source_filename = "src/vec_push_dangling.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Vec = type { ptr, i32, i32 }

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: mustprogress noinline nounwind willreturn memory(readwrite, target_mem: none) uwtable
define dso_local range(i32 0, 2) i32 @vec_push(ptr nofree noundef captures(none) %v, i32 noundef %x) local_unnamed_addr #0 {
entry:
  %len = getelementptr inbounds nuw i8, ptr %v, i64 8
  %0 = load i32, ptr %len, align 8, !tbaa !9
  %cap = getelementptr inbounds nuw i8, ptr %v, i64 12
  %1 = load i32, ptr %cap, align 4, !tbaa !13
  %cmp = icmp eq i32 %0, %1
  %.pre = load ptr, ptr %v, align 8, !tbaa !14
  br i1 %cmp, label %if.then, label %if.end9

if.then:                                          ; preds = %entry
  %tobool.not = icmp eq i32 %0, 0
  %mul = shl nsw i32 %0, 1
  %spec.select = select i1 %tobool.not, i32 1, i32 %mul
  %conv = sext i32 %spec.select to i64
  %mul3 = shl nsw i64 %conv, 2
  %call = tail call ptr @realloc(ptr noundef %.pre, i64 noundef %mul3) #10
  %tobool4.not = icmp eq ptr %call, null
  br i1 %tobool4.not, label %return, label %cleanup.thread

cleanup.thread:                                   ; preds = %if.then
  store ptr %call, ptr %v, align 8, !tbaa !14
  store i32 %spec.select, ptr %cap, align 4, !tbaa !13
  %.pre22 = load i32, ptr %len, align 8, !tbaa !9
  br label %if.end9

if.end9:                                          ; preds = %cleanup.thread, %entry
  %2 = phi i32 [ %.pre22, %cleanup.thread ], [ %0, %entry ]
  %3 = phi ptr [ %call, %cleanup.thread ], [ %.pre, %entry ]
  %inc = add nsw i32 %2, 1
  store i32 %inc, ptr %len, align 8, !tbaa !9
  %idxprom = sext i32 %2 to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr %3, i64 %idxprom
  store i32 %x, ptr %arrayidx, align 4, !tbaa !15
  br label %return

return:                                           ; preds = %if.then, %if.end9
  %retval.1 = phi i32 [ 1, %if.end9 ], [ 0, %if.then ]
  ret i32 %retval.1
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nounwind willreturn allockind("realloc") allocsize(1) memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @realloc(ptr allocptr noundef captures(none), i64 noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: noinline nounwind memory(readwrite, target_mem: none) uwtable
define dso_local i32 @run(i32 noundef %n) local_unnamed_addr #3 {
entry:
  %v = alloca %struct.Vec, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #11
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 8 dereferenceable(16) %v, i8 0, i64 16, i1 false)
  %cmp.not31 = icmp sgt i32 %n, 0
  tail call void @llvm.assume(i1 %cmp.not31)
  %call.peel = call i32 @vec_push(ptr noundef nonnull %v, i32 noundef 0)
  %tobool.not.peel = icmp eq i32 %call.peel, 0
  br i1 %tobool.not.peel, label %if.then, label %if.end.peel

if.end.peel:                                      ; preds = %entry
  %0 = load ptr, ptr %v, align 8
  %exitcond.peel.not = icmp eq i32 %n, 1
  br i1 %exitcond.peel.not, label %for.end, label %for.body

for.body:                                         ; preds = %if.end.peel, %if.end
  %i.033 = phi i32 [ %inc, %if.end ], [ 1, %if.end.peel ]
  %mul = mul nuw nsw i32 %i.033, %i.033
  %call = call i32 @vec_push(ptr noundef nonnull %v, i32 noundef %mul)
  %tobool.not = icmp eq i32 %call, 0
  br i1 %tobool.not, label %if.then, label %if.end

if.then:                                          ; preds = %for.body, %entry
  %1 = load ptr, ptr %v, align 8, !tbaa !14
  tail call void @free(ptr noundef %1)
  br label %cleanup21

if.end:                                           ; preds = %for.body
  %inc = add nuw i32 %i.033, 1
  %exitcond.not = icmp eq i32 %inc, %n
  br i1 %exitcond.not, label %for.end.loopexit, label %for.body, !llvm.loop !16

for.end.loopexit:                                 ; preds = %if.end
  %.pre.pre = load ptr, ptr %v, align 8, !tbaa !14
  br label %for.end

for.end:                                          ; preds = %for.end.loopexit, %if.end.peel
  %.pre = phi ptr [ %.pre.pre, %for.end.loopexit ], [ %0, %if.end.peel ]
  %2 = load i32, ptr %0, align 4, !tbaa !15
  %len = getelementptr inbounds nuw i8, ptr %v, i64 8
  %3 = load i32, ptr %len, align 8, !tbaa !9
  %cmp734 = icmp sgt i32 %3, 0
  br i1 %cmp734, label %for.body9.lr.ph, label %for.cond.cleanup8

for.body9.lr.ph:                                  ; preds = %for.end
  %wide.trip.count = zext nneg i32 %3 to i64
  %min.iters.check = icmp ult i32 %3, 8
  br i1 %min.iters.check, label %for.body9.preheader, label %vector.ph

vector.ph:                                        ; preds = %for.body9.lr.ph
  %n.vec = and i64 %wide.trip.count, 2147483640
  %4 = insertelement <4 x i32> <i32 poison, i32 0, i32 0, i32 0>, i32 %2, i64 0
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i64 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.phi = phi <4 x i32> [ %4, %vector.ph ], [ %7, %vector.body ]
  %vec.phi43 = phi <4 x i32> [ zeroinitializer, %vector.ph ], [ %8, %vector.body ]
  %5 = getelementptr inbounds nuw [4 x i8], ptr %.pre, i64 %index
  %6 = getelementptr inbounds nuw i8, ptr %5, i64 16
  %wide.load = load <4 x i32>, ptr %5, align 4, !tbaa !15
  %wide.load44 = load <4 x i32>, ptr %6, align 4, !tbaa !15
  %7 = add <4 x i32> %wide.load, %vec.phi
  %8 = add <4 x i32> %wide.load44, %vec.phi43
  %index.next = add nuw i64 %index, 8
  %9 = icmp eq i64 %index.next, %n.vec
  br i1 %9, label %middle.block, label %vector.body, !llvm.loop !19

middle.block:                                     ; preds = %vector.body
  %bin.rdx = add <4 x i32> %8, %7
  %10 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %bin.rdx)
  %cmp.n = icmp eq i64 %n.vec, %wide.trip.count
  br i1 %cmp.n, label %for.cond.cleanup8, label %for.body9.preheader

for.body9.preheader:                              ; preds = %for.body9.lr.ph, %middle.block
  %indvars.iv.ph = phi i64 [ 0, %for.body9.lr.ph ], [ %n.vec, %middle.block ]
  %s.035.ph = phi i32 [ %2, %for.body9.lr.ph ], [ %10, %middle.block ]
  br label %for.body9

for.cond.cleanup8:                                ; preds = %for.body9, %middle.block, %for.end
  %s.0.lcssa = phi i32 [ %2, %for.end ], [ %10, %middle.block ], [ %add, %for.body9 ]
  %cap16 = getelementptr inbounds nuw i8, ptr %v, i64 12
  %11 = load i32, ptr %cap16, align 4, !tbaa !13
  tail call void @free(ptr noundef %.pre)
  %add18 = add nsw i32 %11, %s.0.lcssa
  br label %cleanup21

for.body9:                                        ; preds = %for.body9.preheader, %for.body9
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body9 ], [ %indvars.iv.ph, %for.body9.preheader ]
  %s.035 = phi i32 [ %add, %for.body9 ], [ %s.035.ph, %for.body9.preheader ]
  %arrayidx11 = getelementptr inbounds nuw [4 x i8], ptr %.pre, i64 %indvars.iv
  %12 = load i32, ptr %arrayidx11, align 4, !tbaa !15
  %add = add nsw i32 %12, %s.035
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond40.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond40.not, label %for.cond.cleanup8, label %for.body9, !llvm.loop !22

cleanup21:                                        ; preds = %if.then, %for.cond.cleanup8
  %retval.1 = phi i32 [ %add18, %for.cond.cleanup8 ], [ -1, %if.then ]
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #11
  ret i32 %retval.1
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #4

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #5

; Function Attrs: nounwind uwtable
define dso_local noundef range(i32 0, 256) i32 @main() local_unnamed_addr #6 {
entry:
  %call = tail call i32 @run(i32 noundef 10)
  %call1 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call)
  %and = and i32 %call, 255
  ret i32 %and
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #7

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #8

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #9

attributes #0 = { mustprogress noinline nounwind willreturn memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nounwind willreturn allockind("realloc") allocsize(1) memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noinline nounwind memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #5 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #9 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #10 = { allocsize(1) }
attributes #11 = { nounwind }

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
!9 = !{!10, !6, i64 8}
!10 = !{!"Vec", !11, i64 0, !6, i64 8, !6, i64 12}
!11 = !{!"p1 int", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!10, !6, i64 12}
!14 = !{!10, !11, i64 0}
!15 = !{!6, !6, i64 0}
!16 = distinct !{!16, !17, !18}
!17 = !{!"llvm.loop.mustprogress"}
!18 = !{!"llvm.loop.peeled.count", i32 1}
!19 = distinct !{!19, !17, !20, !21}
!20 = !{!"llvm.loop.isvectorized", i32 1}
!21 = !{!"llvm.loop.unroll.runtime.disable"}
!22 = distinct !{!22, !17, !21, !20}
