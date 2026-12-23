; ModuleID = 'src/bst.c'
source_filename = "src/bst.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [34 x i8] c"n=%d sorted=%d found=%d depth=%d\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local nonnull ptr @insert(ptr nofree noundef captures(address_is_null, ret: address, provenance) %t, i32 noundef %k) local_unnamed_addr #0 {
entry:
  %tobool.not = icmp eq ptr %t, null
  br i1 %tobool.not, label %if.then, label %if.end3

if.then:                                          ; preds = %entry
  %call = tail call dereferenceable_or_null(24) ptr @malloc(i64 noundef 24) #13
  %tobool1.not = icmp eq ptr %call, null
  br i1 %tobool1.not, label %if.then2, label %if.end

if.then2:                                         ; preds = %if.then
  tail call void @abort() #14
  unreachable

if.end:                                           ; preds = %if.then
  store i32 %k, ptr %call, align 8, !tbaa !9
  %l = getelementptr inbounds nuw i8, ptr %call, i64 8
  tail call void @llvm.memset.p0.i64(ptr noundef nonnull align 8 dereferenceable(16) %l, i8 0, i64 16, i1 false)
  br label %common.ret32

if.end3:                                          ; preds = %entry
  %0 = load i32, ptr %t, align 8, !tbaa !9
  %cmp = icmp slt i32 %k, %0
  br i1 %cmp, label %if.then5, label %if.else

common.ret32:                                     ; preds = %if.else, %if.end, %if.then11, %if.then5
  %common.ret32.op = phi ptr [ %t, %if.then11 ], [ %t, %if.then5 ], [ %t, %if.else ], [ %call, %if.end ]
  ret ptr %common.ret32.op

if.then5:                                         ; preds = %if.end3
  %l6 = getelementptr inbounds nuw i8, ptr %t, i64 8
  %1 = load ptr, ptr %l6, align 8, !tbaa !13
  %call7 = tail call ptr @insert(ptr noundef %1, i32 noundef %k)
  store ptr %call7, ptr %l6, align 8, !tbaa !13
  br label %common.ret32

if.else:                                          ; preds = %if.end3
  %cmp10 = icmp sgt i32 %k, %0
  br i1 %cmp10, label %if.then11, label %common.ret32

if.then11:                                        ; preds = %if.else
  %r12 = getelementptr inbounds nuw i8, ptr %t, i64 16
  %2 = load ptr, ptr %r12, align 8, !tbaa !14
  %call13 = tail call ptr @insert(ptr noundef %2, i32 noundef %k)
  store ptr %call13, ptr %r12, align 8, !tbaa !14
  br label %common.ret32
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local range(i32 0, 2) i32 @contains(ptr nofree noundef readonly captures(address_is_null) %t, i32 noundef %k) local_unnamed_addr #4 {
entry:
  %tobool.not8 = icmp eq ptr %t, null
  br i1 %tobool.not8, label %return, label %while.body

while.body:                                       ; preds = %entry, %if.end
  %t.addr.09 = phi ptr [ %cond, %if.end ], [ %t, %entry ]
  %0 = load i32, ptr %t.addr.09, align 8, !tbaa !9
  %cmp = icmp eq i32 %k, %0
  br i1 %cmp, label %return, label %if.end

if.end:                                           ; preds = %while.body
  %cmp2 = icmp slt i32 %k, %0
  %cond.in.v = select i1 %cmp2, i64 8, i64 16
  %cond.in = getelementptr inbounds nuw i8, ptr %t.addr.09, i64 %cond.in.v
  %cond = load ptr, ptr %cond.in, align 8, !tbaa !15
  %tobool.not = icmp eq ptr %cond, null
  br i1 %tobool.not, label %return, label %while.body, !llvm.loop !16

return:                                           ; preds = %while.body, %if.end, %entry
  %retval.0 = phi i32 [ 0, %entry ], [ 0, %if.end ], [ 1, %while.body ]
  ret i32 %retval.0
}

; Function Attrs: nofree noinline nosync nounwind memory(readwrite, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @inorder(ptr nofree noundef readonly captures(address_is_null) %t, ptr nofree noundef writeonly captures(none) %out, i32 noundef %i) local_unnamed_addr #5 {
entry:
  %tobool.not10 = icmp eq ptr %t, null
  br i1 %tobool.not10, label %return, label %if.end

if.end:                                           ; preds = %entry, %if.end
  %i.tr12 = phi i32 [ %inc, %if.end ], [ %i, %entry ]
  %t.tr11 = phi ptr [ %2, %if.end ], [ %t, %entry ]
  %l = getelementptr inbounds nuw i8, ptr %t.tr11, i64 8
  %0 = load ptr, ptr %l, align 8, !tbaa !13
  %call = tail call i32 @inorder(ptr noundef %0, ptr noundef %out, i32 noundef %i.tr12)
  %1 = load i32, ptr %t.tr11, align 8, !tbaa !9
  %inc = add nsw i32 %call, 1
  %idxprom = sext i32 %call to i64
  %arrayidx = getelementptr inbounds [4 x i8], ptr %out, i64 %idxprom
  store i32 %1, ptr %arrayidx, align 4, !tbaa !18
  %r = getelementptr inbounds nuw i8, ptr %t.tr11, i64 16
  %2 = load ptr, ptr %r, align 8, !tbaa !14
  %tobool.not = icmp eq ptr %2, null
  br i1 %tobool.not, label %return, label %if.end

return:                                           ; preds = %if.end, %entry
  %i.tr.lcssa = phi i32 [ %i, %entry ], [ %inc, %if.end ]
  ret i32 %i.tr.lcssa
}

; Function Attrs: nofree noinline nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local range(i32 -2147483646, -2147483648) i32 @depth(ptr nofree noundef readonly captures(address_is_null) %t) local_unnamed_addr #6 {
entry:
  %tobool.not = icmp eq ptr %t, null
  br i1 %tobool.not, label %common.ret6, label %if.end

common.ret6:                                      ; preds = %entry, %if.end
  %common.ret6.op = phi i32 [ %add, %if.end ], [ 0, %entry ]
  ret i32 %common.ret6.op

if.end:                                           ; preds = %entry
  %l = getelementptr inbounds nuw i8, ptr %t, i64 8
  %0 = load ptr, ptr %l, align 8, !tbaa !13
  %call = tail call i32 @depth(ptr noundef %0)
  %r = getelementptr inbounds nuw i8, ptr %t, i64 16
  %1 = load ptr, ptr %r, align 8, !tbaa !14
  %call1 = tail call i32 @depth(ptr noundef %1)
  %cond = tail call i32 @llvm.smax.i32(i32 %call, i32 %call1)
  %add = add nsw i32 %cond, 1
  br label %common.ret6
}

; Function Attrs: noinline nounwind memory(readwrite, target_mem: none) uwtable
define dso_local void @destroy(ptr noundef captures(address_is_null) %t) local_unnamed_addr #7 {
entry:
  %tobool.not = icmp eq ptr %t, null
  br i1 %tobool.not, label %common.ret4, label %if.end

common.ret4:                                      ; preds = %entry, %if.end
  ret void

if.end:                                           ; preds = %entry
  %l = getelementptr inbounds nuw i8, ptr %t, i64 8
  %0 = load ptr, ptr %l, align 8, !tbaa !13
  tail call void @destroy(ptr noundef %0)
  %r = getelementptr inbounds nuw i8, ptr %t, i64 16
  %1 = load ptr, ptr %r, align 8, !tbaa !14
  tail call void @destroy(ptr noundef %1)
  tail call void @free(ptr noundef nonnull %t)
  br label %common.ret4
}

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #8

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #9 {
entry:
  %out = alloca [16 x i32], align 16
  %call = tail call ptr @insert(ptr noundef null, i32 noundef 50)
  %call.1 = tail call ptr @insert(ptr noundef nonnull %call, i32 noundef 30)
  %call.2 = tail call ptr @insert(ptr noundef nonnull %call.1, i32 noundef 70)
  %call.3 = tail call ptr @insert(ptr noundef nonnull %call.2, i32 noundef 20)
  %call.4 = tail call ptr @insert(ptr noundef nonnull %call.3, i32 noundef 40)
  %call.5 = tail call ptr @insert(ptr noundef nonnull %call.4, i32 noundef 60)
  %call.6 = tail call ptr @insert(ptr noundef nonnull %call.5, i32 noundef 80)
  %call.7 = tail call ptr @insert(ptr noundef nonnull %call.6, i32 noundef 30)
  %call.8 = tail call ptr @insert(ptr noundef nonnull %call.7, i32 noundef 65)
  call void @llvm.lifetime.start.p0(ptr nonnull %out) #15
  %call1 = call i32 @inorder(ptr noundef nonnull %call.8, ptr noundef nonnull %out, i32 noundef 0)
  %cmp442 = icmp sgt i32 %call1, 1
  br i1 %cmp442, label %for.body6.preheader, label %for.cond.cleanup5

for.body6.preheader:                              ; preds = %entry
  %wide.trip.count = zext nneg i32 %call1 to i64
  %0 = add nsw i64 %wide.trip.count, -1
  %min.iters.check = icmp ult i32 %call1, 9
  br i1 %min.iters.check, label %for.body6.preheader52, label %vector.ph

vector.ph:                                        ; preds = %for.body6.preheader
  %n.vec = and i64 %0, -8
  %1 = or disjoint i64 %n.vec, 1
  br label %vector.body

vector.body:                                      ; preds = %vector.body, %vector.ph
  %index = phi i64 [ 0, %vector.ph ], [ %index.next, %vector.body ]
  %vec.phi = phi <4 x i1> [ zeroinitializer, %vector.ph ], [ %8, %vector.body ]
  %vec.phi48 = phi <4 x i1> [ zeroinitializer, %vector.ph ], [ %9, %vector.body ]
  %2 = getelementptr [4 x i8], ptr %out, i64 %index
  %3 = getelementptr i8, ptr %2, i64 4
  %4 = getelementptr i8, ptr %2, i64 16
  %wide.load = load <4 x i32>, ptr %2, align 16, !tbaa !18
  %wide.load49 = load <4 x i32>, ptr %4, align 16, !tbaa !18
  %5 = getelementptr i8, ptr %2, i64 20
  %wide.load50 = load <4 x i32>, ptr %3, align 4, !tbaa !18
  %wide.load51 = load <4 x i32>, ptr %5, align 4, !tbaa !18
  %6 = icmp sge <4 x i32> %wide.load, %wide.load50
  %7 = icmp sge <4 x i32> %wide.load49, %wide.load51
  %8 = or <4 x i1> %vec.phi, %6
  %9 = or <4 x i1> %vec.phi48, %7
  %index.next = add nuw i64 %index, 8
  %10 = icmp eq i64 %index.next, %n.vec
  br i1 %10, label %middle.block, label %vector.body, !llvm.loop !19

middle.block:                                     ; preds = %vector.body
  %bin.rdx = or <4 x i1> %9, %8
  %bin.rdx.fr = freeze <4 x i1> %bin.rdx
  %11 = bitcast <4 x i1> %bin.rdx.fr to i4
  %.not = icmp eq i4 %11, 0
  %rdx.select = zext i1 %.not to i32
  %cmp.n = icmp eq i64 %0, %n.vec
  br i1 %cmp.n, label %for.cond.cleanup5, label %for.body6.preheader52

for.body6.preheader52:                            ; preds = %for.body6.preheader, %middle.block
  %indvars.iv.ph = phi i64 [ 1, %for.body6.preheader ], [ %1, %middle.block ]
  %ok.043.ph = phi i32 [ 1, %for.body6.preheader ], [ %rdx.select, %middle.block ]
  br label %for.body6

for.cond.cleanup5:                                ; preds = %for.body6, %middle.block, %entry
  %ok.0.lcssa = phi i32 [ 1, %entry ], [ %rdx.select, %middle.block ], [ %spec.select, %for.body6 ]
  %call15 = tail call i32 @contains(ptr noundef nonnull %call.8, i32 noundef 65)
  %call16 = tail call i32 @contains(ptr noundef nonnull %call.8, i32 noundef 20)
  %add = add nuw nsw i32 %call16, %call15
  %call17 = tail call i32 @contains(ptr noundef nonnull %call.8, i32 noundef 55)
  %add18 = add nuw nsw i32 %add, %call17
  %call19 = tail call i32 @depth(ptr noundef nonnull %call.8)
  tail call void @destroy(ptr noundef nonnull %call.8)
  %call20 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call1, i32 noundef %ok.0.lcssa, i32 noundef %add18, i32 noundef %call19)
  %tobool.not = icmp eq i32 %ok.0.lcssa, 0
  %spec.select47 = select i1 %tobool.not, i32 0, i32 100
  %mul = mul nsw i32 %call19, 10
  %add21 = add nuw nsw i32 %add18, %spec.select47
  %add22 = add i32 %add21, %mul
  call void @llvm.lifetime.end.p0(ptr nonnull %out) #15
  ret i32 %add22

for.body6:                                        ; preds = %for.body6.preheader52, %for.body6
  %indvars.iv = phi i64 [ %indvars.iv.next, %for.body6 ], [ %indvars.iv.ph, %for.body6.preheader52 ]
  %ok.043 = phi i32 [ %spec.select, %for.body6 ], [ %ok.043.ph, %for.body6.preheader52 ]
  %12 = getelementptr [4 x i8], ptr %out, i64 %indvars.iv
  %arrayidx8 = getelementptr i8, ptr %12, i64 -4
  %13 = load i32, ptr %arrayidx8, align 4, !tbaa !18
  %14 = load i32, ptr %12, align 4, !tbaa !18
  %cmp11.not = icmp slt i32 %13, %14
  %cmp11.not.fr = freeze i1 %cmp11.not
  %spec.select = select i1 %cmp11.not.fr, i32 %ok.043, i32 0
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup5, label %for.body6, !llvm.loop !22
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #10

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #11

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #12

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nofree noinline nosync nounwind memory(readwrite, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nofree noinline nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { noinline nounwind memory(readwrite, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #9 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #11 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #12 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #13 = { allocsize(0) }
attributes #14 = { noreturn nounwind }
attributes #15 = { nounwind }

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
!10 = !{!"T", !6, i64 0, !11, i64 8, !11, i64 16}
!11 = !{!"p1 _ZTS1T", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!10, !11, i64 8}
!14 = !{!10, !11, i64 16}
!15 = !{!11, !11, i64 0}
!16 = distinct !{!16, !17}
!17 = !{!"llvm.loop.mustprogress"}
!18 = !{!6, !6, i64 0}
!19 = distinct !{!19, !17, !20, !21}
!20 = !{!"llvm.loop.isvectorized", i32 1}
!21 = !{!"llvm.loop.unroll.runtime.disable"}
!22 = distinct !{!22, !17, !21, !20}
