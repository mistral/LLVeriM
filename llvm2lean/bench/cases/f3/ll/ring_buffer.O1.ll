; ModuleID = 'src/ring_buffer.c'
source_filename = "src/ring_buffer.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [26 x i8] c"pushed=%d popped=%d s=%d\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local nonnull ptr @ring_new(i32 noundef %cap) local_unnamed_addr #0 {
entry:
  %call = tail call dereferenceable_or_null(24) ptr @malloc(i64 noundef 24) #10
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  tail call void @abort() #11
  unreachable

if.end:                                           ; preds = %entry
  %conv = zext i32 %cap to i64
  %mul = shl nuw nsw i64 %conv, 2
  %call1 = tail call ptr @malloc(i64 noundef %mul) #10
  store ptr %call1, ptr %call, align 8, !tbaa !9
  %tobool3.not = icmp eq ptr %call1, null
  br i1 %tobool3.not, label %if.then4, label %if.end5

if.then4:                                         ; preds = %if.end
  tail call void @abort() #11
  unreachable

if.end5:                                          ; preds = %if.end
  %head = getelementptr inbounds nuw i8, ptr %call, i64 8
  store i32 0, ptr %head, align 8, !tbaa !13
  %count = getelementptr inbounds nuw i8, ptr %call, i64 12
  store i32 0, ptr %count, align 4, !tbaa !14
  %cap6 = getelementptr inbounds nuw i8, ptr %call, i64 16
  store i32 %cap, ptr %cap6, align 8, !tbaa !15
  ret ptr %call
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none) uwtable
define dso_local range(i32 0, 2) i32 @ring_push(ptr nofree noundef captures(none) %r, i32 noundef %x) local_unnamed_addr #4 {
entry:
  %count = getelementptr inbounds nuw i8, ptr %r, i64 12
  %0 = load i32, ptr %count, align 4, !tbaa !14
  %cap = getelementptr inbounds nuw i8, ptr %r, i64 16
  %1 = load i32, ptr %cap, align 8, !tbaa !15
  %cmp = icmp eq i32 %0, %1
  br i1 %cmp, label %return, label %if.end

if.end:                                           ; preds = %entry
  %2 = load ptr, ptr %r, align 8, !tbaa !9
  %head = getelementptr inbounds nuw i8, ptr %r, i64 8
  %3 = load i32, ptr %head, align 8, !tbaa !13
  %add = add i32 %3, %0
  %rem = urem i32 %add, %1
  %idxprom = zext i32 %rem to i64
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %2, i64 %idxprom
  store i32 %x, ptr %arrayidx, align 4, !tbaa !16
  %4 = load i32, ptr %count, align 4, !tbaa !14
  %inc = add i32 %4, 1
  store i32 %inc, ptr %count, align 4, !tbaa !14
  br label %return

return:                                           ; preds = %entry, %if.end
  %retval.0 = phi i32 [ 1, %if.end ], [ 0, %entry ]
  ret i32 %retval.0
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: readwrite, inaccessiblemem: none, target_mem: none) uwtable
define dso_local range(i32 0, 2) i32 @ring_pop(ptr nofree noundef captures(none) %r, ptr nofree noundef writeonly captures(none) %out) local_unnamed_addr #5 {
entry:
  %count = getelementptr inbounds nuw i8, ptr %r, i64 12
  %0 = load i32, ptr %count, align 4, !tbaa !14
  %cmp = icmp eq i32 %0, 0
  br i1 %cmp, label %return, label %if.end

if.end:                                           ; preds = %entry
  %1 = load ptr, ptr %r, align 8, !tbaa !9
  %head = getelementptr inbounds nuw i8, ptr %r, i64 8
  %2 = load i32, ptr %head, align 8, !tbaa !13
  %idxprom = zext i32 %2 to i64
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %idxprom
  %3 = load i32, ptr %arrayidx, align 4, !tbaa !16
  store i32 %3, ptr %out, align 4, !tbaa !16
  %4 = load i32, ptr %head, align 8, !tbaa !13
  %add = add i32 %4, 1
  %cap = getelementptr inbounds nuw i8, ptr %r, i64 16
  %5 = load i32, ptr %cap, align 8, !tbaa !15
  %rem = urem i32 %add, %5
  store i32 %rem, ptr %head, align 8, !tbaa !13
  %6 = load i32, ptr %count, align 4, !tbaa !14
  %dec = add i32 %6, -1
  store i32 %dec, ptr %count, align 4, !tbaa !14
  br label %return

return:                                           ; preds = %entry, %if.end
  %retval.0 = phi i32 [ 1, %if.end ], [ 0, %entry ]
  ret i32 %retval.0
}

; Function Attrs: mustprogress noinline nounwind willreturn memory(readwrite, target_mem: none) uwtable
define dso_local void @ring_free(ptr noundef captures(none) %r) local_unnamed_addr #6 {
entry:
  %0 = load ptr, ptr %r, align 8, !tbaa !9
  tail call void @free(ptr noundef %0)
  tail call void @free(ptr noundef %r)
  ret void
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #7

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #8 {
entry:
  %x = alloca i32, align 4
  %call = tail call ptr @ring_new(i32 noundef 4)
  call void @llvm.lifetime.start.p0(ptr nonnull %x) #12
  br label %for.body

for.body:                                         ; preds = %entry, %for.body
  %i.045 = phi i32 [ 1, %entry ], [ %inc, %for.body ]
  %pushed.044 = phi i32 [ 0, %entry ], [ %add, %for.body ]
  %call1 = tail call i32 @ring_push(ptr noundef nonnull %call, i32 noundef %i.045)
  %add = add nuw nsw i32 %call1, %pushed.044
  %inc = add nuw nsw i32 %i.045, 1
  %exitcond.not = icmp eq i32 %inc, 7
  br i1 %exitcond.not, label %for.body6, label %for.body, !llvm.loop !17

for.body6:                                        ; preds = %for.body, %for.body6
  %i2.048 = phi i32 [ %inc11, %for.body6 ], [ 0, %for.body ]
  %s.047 = phi i32 [ %s.1, %for.body6 ], [ 0, %for.body ]
  %popped.046 = phi i32 [ %popped.1, %for.body6 ], [ 0, %for.body ]
  %call7 = call i32 @ring_pop(ptr noundef nonnull %call, ptr noundef nonnull %x)
  %tobool.not.not = icmp eq i32 %call7, 0
  %0 = load i32, ptr %x, align 4
  %popped.1 = add nuw nsw i32 %call7, %popped.046
  %add9 = select i1 %tobool.not.not, i32 0, i32 %0
  %s.1 = add nsw i32 %add9, %s.047
  %inc11 = add nuw nsw i32 %i2.048, 1
  %cmp4 = icmp eq i32 %i2.048, 0
  br i1 %cmp4, label %for.body6, label %for.body17, !llvm.loop !20

while.cond.preheader:                             ; preds = %for.body17
  %call2351 = call i32 @ring_pop(ptr noundef nonnull %call, ptr noundef nonnull %x)
  %tobool24.not52 = icmp eq i32 %call2351, 0
  br i1 %tobool24.not52, label %while.end, label %while.body

for.body17:                                       ; preds = %for.body6, %for.body17
  %i13.050 = phi i32 [ %inc21, %for.body17 ], [ 7, %for.body6 ]
  %pushed.149 = phi i32 [ %add19, %for.body17 ], [ %add, %for.body6 ]
  %call18 = tail call i32 @ring_push(ptr noundef nonnull %call, i32 noundef %i13.050)
  %add19 = add nuw nsw i32 %call18, %pushed.149
  %inc21 = add nuw nsw i32 %i13.050, 1
  %exitcond56.not = icmp eq i32 %inc21, 10
  br i1 %exitcond56.not, label %while.cond.preheader, label %for.body17, !llvm.loop !21

while.body:                                       ; preds = %while.cond.preheader, %while.body
  %s.254 = phi i32 [ %add26, %while.body ], [ %s.1, %while.cond.preheader ]
  %popped.253 = phi i32 [ %inc25, %while.body ], [ %popped.1, %while.cond.preheader ]
  %inc25 = add nuw nsw i32 %popped.253, 1
  %mul = shl nsw i32 %s.254, 1
  %1 = load i32, ptr %x, align 4, !tbaa !16
  %add26 = add nsw i32 %1, %mul
  %call23 = call i32 @ring_pop(ptr noundef nonnull %call, ptr noundef nonnull %x)
  %tobool24.not = icmp eq i32 %call23, 0
  br i1 %tobool24.not, label %while.end, label %while.body, !llvm.loop !22

while.end:                                        ; preds = %while.body, %while.cond.preheader
  %popped.2.lcssa = phi i32 [ %popped.1, %while.cond.preheader ], [ %inc25, %while.body ]
  %s.2.lcssa = phi i32 [ %s.1, %while.cond.preheader ], [ %add26, %while.body ]
  tail call void @ring_free(ptr noundef nonnull %call)
  %call27 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add19, i32 noundef %popped.2.lcssa, i32 noundef %s.2.lcssa)
  call void @llvm.lifetime.end.p0(ptr nonnull %x) #12
  ret i32 %s.2.lcssa
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #9

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: readwrite, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { mustprogress noinline nounwind willreturn memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = !{!10, !11, i64 0}
!10 = !{!"Ring", !11, i64 0, !6, i64 8, !6, i64 12, !6, i64 16}
!11 = !{!"p1 int", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!10, !6, i64 8}
!14 = !{!10, !6, i64 12}
!15 = !{!10, !6, i64 16}
!16 = !{!6, !6, i64 0}
!17 = distinct !{!17, !18, !19}
!18 = !{!"llvm.loop.mustprogress"}
!19 = !{!"llvm.loop.unroll.disable"}
!20 = distinct !{!20, !18, !19}
!21 = distinct !{!21, !18, !19}
!22 = distinct !{!22, !18, !19}
