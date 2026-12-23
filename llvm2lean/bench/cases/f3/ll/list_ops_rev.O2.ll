; ModuleID = 'src/list_ops_rev.c'
source_filename = "src/list_ops_rev.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local nonnull ptr @push(ptr noundef %h, i32 noundef %v) local_unnamed_addr #0 {
entry:
  %call = tail call dereferenceable_or_null(16) ptr @malloc(i64 noundef 16) #13
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  tail call void @abort() #14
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
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !16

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
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !17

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
  tail call void @free(ptr noundef nonnull %h.addr.04)
  %tobool.not = icmp eq ptr %0, null
  br i1 %tobool.not, label %while.end, label %while.body, !llvm.loop !18

while.end:                                        ; preds = %while.body, %entry
  ret void
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #6

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @calloc_sum(i32 noundef %n) local_unnamed_addr #7 {
entry:
  %conv = sext i32 %n to i64
  %call = tail call ptr @calloc(i64 noundef %conv, i64 noundef 4) #15
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %for.cond.preheader

for.cond.preheader:                               ; preds = %entry
  %cmp24 = icmp sgt i32 %n, 0
  br i1 %cmp24, label %for.body.preheader, label %for.cond.cleanup6

for.body.preheader:                               ; preds = %for.cond.preheader
  %0 = add nsw i64 %conv, -1
  %1 = udiv i64 %0, 3
  %2 = add nuw nsw i64 %1, 1
  %xtraiter = and i64 %2, 7
  %3 = icmp ult i32 %n, 22
  br i1 %3, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %2, 9223372036854775800
  br label %for.body

if.then:                                          ; preds = %entry
  tail call void @abort() #14
  unreachable

for.body7.preheader.unr-lcssa:                    ; preds = %for.body
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.body7.preheader, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.body7.preheader.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next.7, %for.body7.preheader.unr-lcssa ]
  %lcmp.mod37 = icmp ne i64 %xtraiter, 0
  tail call void @llvm.assume(i1 %lcmp.mod37)
  br label %for.body.epil

for.body.epil:                                    ; preds = %for.body.epil, %for.body.epil.preheader
  %indvars.iv.epil = phi i64 [ %indvars.iv.next.epil, %for.body.epil ], [ %indvars.iv.epil.init, %for.body.epil.preheader ]
  %epil.iter = phi i64 [ %epil.iter.next, %for.body.epil ], [ 0, %for.body.epil.preheader ]
  %arrayidx.epil = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.epil
  %4 = trunc nuw nsw i64 %indvars.iv.epil to i32
  store i32 %4, ptr %arrayidx.epil, align 4, !tbaa !19
  %indvars.iv.next.epil = add nuw nsw i64 %indvars.iv.epil, 3
  %epil.iter.next = add i64 %epil.iter, 1
  %epil.iter.cmp.not = icmp eq i64 %epil.iter.next, %xtraiter
  br i1 %epil.iter.cmp.not, label %for.body7.preheader, label %for.body.epil, !llvm.loop !20

for.body7.preheader:                              ; preds = %for.body.epil, %for.body7.preheader.unr-lcssa
  %wide.trip.count = zext nneg i32 %n to i64
  %min.iters.check = icmp ult i32 %n, 8
  br i1 %min.iters.check, label %for.body7.preheader35, label %vector.ph

vector.ph:                                        ; preds = %for.body7.preheader
  %n.vec = and i64 %wide.trip.count, 2147483640
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i64 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.phi = phi <4 x i32> [ zeroinitializer, %vector.ph ], [ %7, %vector.body ]
  %vec.phi33 = phi <4 x i32> [ zeroinitializer, %vector.ph ], [ %8, %vector.body ]
  %5 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %index
  %6 = getelementptr inbounds nuw i8, ptr %5, i64 16
  %wide.load = load <4 x i32>, ptr %5, align 4, !tbaa !19
  %wide.load34 = load <4 x i32>, ptr %6, align 4, !tbaa !19
  %7 = add <4 x i32> %wide.load, %vec.phi
  %8 = add <4 x i32> %wide.load34, %vec.phi33
  %index.next = add nuw i64 %index, 8
  %9 = icmp eq i64 %index.next, %n.vec
  br i1 %9, label %middle.block, label %vector.body, !llvm.loop !22

middle.block:                                     ; preds = %vector.body
  %bin.rdx = add <4 x i32> %8, %7
  %10 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %bin.rdx)
  %cmp.n = icmp eq i64 %n.vec, %wide.trip.count
  br i1 %cmp.n, label %for.cond.cleanup6, label %for.body7.preheader35

for.body7.preheader35:                            ; preds = %for.body7.preheader, %middle.block
  %indvars.iv30.ph = phi i64 [ 0, %for.body7.preheader ], [ %n.vec, %middle.block ]
  %s.027.ph = phi i32 [ 0, %for.body7.preheader ], [ %10, %middle.block ]
  br label %for.body7

for.body:                                         ; preds = %for.body, %for.body.preheader.new
  %indvars.iv = phi i64 [ 0, %for.body.preheader.new ], [ %indvars.iv.next.7, %for.body ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.7, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv
  %11 = trunc nuw nsw i64 %indvars.iv to i32
  store i32 %11, ptr %arrayidx, align 4, !tbaa !19
  %indvars.iv.next = or disjoint i64 %indvars.iv, 3
  %arrayidx.1 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next
  %12 = trunc nuw nsw i64 %indvars.iv.next to i32
  store i32 %12, ptr %arrayidx.1, align 4, !tbaa !19
  %indvars.iv.next.1 = or disjoint i64 %indvars.iv, 6
  %arrayidx.2 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.1
  %13 = trunc nuw nsw i64 %indvars.iv.next.1 to i32
  store i32 %13, ptr %arrayidx.2, align 4, !tbaa !19
  %indvars.iv.next.2 = add nuw nsw i64 %indvars.iv, 9
  %arrayidx.3 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.2
  %14 = trunc nuw nsw i64 %indvars.iv.next.2 to i32
  store i32 %14, ptr %arrayidx.3, align 4, !tbaa !19
  %indvars.iv.next.3 = add nuw nsw i64 %indvars.iv, 12
  %arrayidx.4 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.3
  %15 = trunc nuw nsw i64 %indvars.iv.next.3 to i32
  store i32 %15, ptr %arrayidx.4, align 4, !tbaa !19
  %indvars.iv.next.4 = add nuw nsw i64 %indvars.iv, 15
  %arrayidx.5 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.4
  %16 = trunc nuw nsw i64 %indvars.iv.next.4 to i32
  store i32 %16, ptr %arrayidx.5, align 4, !tbaa !19
  %indvars.iv.next.5 = add nuw nsw i64 %indvars.iv, 18
  %arrayidx.6 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.5
  %17 = trunc nuw nsw i64 %indvars.iv.next.5 to i32
  store i32 %17, ptr %arrayidx.6, align 4, !tbaa !19
  %indvars.iv.next.6 = add nuw nsw i64 %indvars.iv, 21
  %arrayidx.7 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv.next.6
  %18 = trunc nuw nsw i64 %indvars.iv.next.6 to i32
  store i32 %18, ptr %arrayidx.7, align 4, !tbaa !19
  %indvars.iv.next.7 = add nuw nsw i64 %indvars.iv, 24
  %niter.next.7 = add i64 %niter, 8
  %niter.ncmp.7.not = icmp eq i64 %niter.next.7, %unroll_iter
  br i1 %niter.ncmp.7.not, label %for.body7.preheader.unr-lcssa, label %for.body, !llvm.loop !25

for.cond.cleanup6:                                ; preds = %for.body7, %middle.block, %for.cond.preheader
  %s.0.lcssa = phi i32 [ 0, %for.cond.preheader ], [ %10, %middle.block ], [ %add10, %for.body7 ]
  tail call void @free(ptr noundef nonnull %call)
  ret i32 %s.0.lcssa

for.body7:                                        ; preds = %for.body7.preheader35, %for.body7
  %indvars.iv30 = phi i64 [ %indvars.iv.next31, %for.body7 ], [ %indvars.iv30.ph, %for.body7.preheader35 ]
  %s.027 = phi i32 [ %add10, %for.body7 ], [ %s.027.ph, %for.body7.preheader35 ]
  %arrayidx9 = getelementptr inbounds nuw [4 x i8], ptr %call, i64 %indvars.iv30
  %19 = load i32, ptr %arrayidx9, align 4, !tbaa !19
  %add10 = add nsw i32 %19, %s.027
  %indvars.iv.next31 = add nuw nsw i64 %indvars.iv30, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next31, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup6, label %for.body7, !llvm.loop !26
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

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #11

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #12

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
attributes #11 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #12 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #13 = { allocsize(0) }
attributes #14 = { noreturn nounwind }
attributes #15 = { allocsize(0,1) }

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
!14 = distinct !{!14, !15}
!15 = !{!"llvm.loop.mustprogress"}
!16 = distinct !{!16, !15}
!17 = distinct !{!17, !15}
!18 = distinct !{!18, !15}
!19 = !{!6, !6, i64 0}
!20 = distinct !{!20, !21}
!21 = !{!"llvm.loop.unroll.disable"}
!22 = distinct !{!22, !15, !23, !24}
!23 = !{!"llvm.loop.isvectorized", i32 1}
!24 = !{!"llvm.loop.unroll.runtime.disable"}
!25 = distinct !{!25, !15}
!26 = distinct !{!26, !15, !24, !23}
