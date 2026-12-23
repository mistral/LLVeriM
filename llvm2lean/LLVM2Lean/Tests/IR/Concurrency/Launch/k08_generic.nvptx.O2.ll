; ModuleID = 'k08_generic.cu'
source_filename = "k08_generic.cu"
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@_ZZ7genericPfPiE1s = internal addrspace(3) global [64 x float] undef, align 4

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind memory(argmem: readwrite)
define dso_local void @_Z4axpyPfPKffi(ptr nofree noundef captures(none) %0, ptr nofree noundef readonly captures(none) %1, float noundef %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = icmp sgt i32 %3, 0
  br i1 %5, label %6, label %23

6:                                                ; preds = %4
  %7 = and i32 %3, 1
  %8 = icmp eq i32 %3, 1
  br i1 %8, label %13, label %9

9:                                                ; preds = %6
  %10 = and i32 %3, 2147483646
  br label %24

11:                                               ; preds = %24
  %12 = icmp eq i32 %7, 0
  br i1 %12, label %23, label %13

13:                                               ; preds = %11, %6
  %14 = phi i32 [ 0, %6 ], [ %42, %11 ]
  %15 = trunc i32 %3 to i1
  tail call void @llvm.assume(i1 %15)
  %16 = zext nneg i32 %14 to i64
  %17 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %16
  %18 = load float, ptr %17, align 4, !tbaa !8
  %19 = fmul contract float %2, %18
  %20 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %16
  %21 = load float, ptr %20, align 4, !tbaa !8
  %22 = fadd contract float %21, %19
  store float %22, ptr %20, align 4, !tbaa !8
  br label %23

23:                                               ; preds = %13, %11, %4
  ret void

24:                                               ; preds = %24, %9
  %25 = phi i32 [ 0, %9 ], [ %42, %24 ]
  %26 = phi i32 [ 0, %9 ], [ %43, %24 ]
  %27 = zext nneg i32 %25 to i64
  %28 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %27
  %29 = load float, ptr %28, align 4, !tbaa !8
  %30 = fmul contract float %2, %29
  %31 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %27
  %32 = load float, ptr %31, align 4, !tbaa !8
  %33 = fadd contract float %32, %30
  store float %33, ptr %31, align 4, !tbaa !8
  %34 = or disjoint i32 %25, 1
  %35 = zext nneg i32 %34 to i64
  %36 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %35
  %37 = load float, ptr %36, align 4, !tbaa !8
  %38 = fmul contract float %2, %37
  %39 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %35
  %40 = load float, ptr %39, align 4, !tbaa !8
  %41 = fadd contract float %40, %38
  store float %41, ptr %39, align 4, !tbaa !8
  %42 = add nuw nsw i32 %25, 2
  %43 = add i32 %26, 2
  %44 = icmp eq i32 %43, %10
  br i1 %44, label %11, label %24, !llvm.loop !10
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define dso_local noundef range(i32 0, 4) i32 @_Z5whichPKv(ptr nofree noundef readnone captures(none) %0) local_unnamed_addr #2 {
  %2 = tail call i1 @llvm.nvvm.isspacep.shared(ptr %0)
  %3 = tail call i1 @llvm.nvvm.isspacep.global(ptr %0)
  %4 = tail call i1 @llvm.nvvm.isspacep.local(ptr %0)
  %5 = select i1 %4, i32 3, i32 0
  %6 = select i1 %3, i32 2, i32 %5
  %7 = select i1 %2, i32 1, i32 %6
  ret i32 %7
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i1 @llvm.nvvm.isspacep.shared(ptr captures(none)) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i1 @llvm.nvvm.isspacep.global(ptr captures(none)) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i1 @llvm.nvvm.isspacep.local(ptr captures(none)) #3

; Function Attrs: convergent mustprogress noinline norecurse nounwind
define dso_local ptx_kernel void @_Z7genericPfPi(ptr nofree noundef captures(none) %0, ptr nofree noundef writeonly captures(none) %1) local_unnamed_addr #4 {
  %3 = alloca [4 x float], align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %3) #8
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 4 dereferenceable(16) %3, i8 0, i64 16, i1 false)
  %4 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %5 = zext nneg i32 %4 to i64
  %6 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %5
  %7 = load float, ptr %6, align 4, !tbaa !8
  %8 = getelementptr inbounds nuw [4 x i8], ptr addrspacecast (ptr addrspace(3) @_ZZ7genericPfPiE1s to ptr), i64 %5
  store float %7, ptr %8, align 4, !tbaa !8
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %9 = getelementptr inbounds nuw i8, ptr %0, i64 256
  tail call void @_Z4axpyPfPKffi(ptr noundef nonnull %9, ptr noundef addrspacecast (ptr addrspace(3) @_ZZ7genericPfPiE1s to ptr), float noundef 2.000000e+00, i32 noundef 4) #9
  tail call void @_Z4axpyPfPKffi(ptr noundef addrspacecast (ptr addrspace(3) @_ZZ7genericPfPiE1s to ptr), ptr noundef %0, float noundef 3.000000e+00, i32 noundef 4) #9
  call void @_Z4axpyPfPKffi(ptr noundef nonnull %3, ptr noundef %0, float noundef 1.000000e+00, i32 noundef 4) #9
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %10 = load float, ptr %8, align 4, !tbaa !8
  %11 = and i32 %4, 3
  %12 = zext nneg i32 %11 to i64
  %13 = getelementptr inbounds nuw [4 x i8], ptr %3, i64 %12
  %14 = load float, ptr %13, align 4, !tbaa !8
  %15 = fadd contract float %10, %14
  store float %15, ptr %6, align 4, !tbaa !8
  %16 = tail call noundef i32 @_Z5whichPKv(ptr noundef addrspacecast (ptr addrspace(3) @_ZZ7genericPfPiE1s to ptr)) #9
  %17 = mul nuw nsw i32 %4, 3
  %18 = zext nneg i32 %17 to i64
  %19 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %18
  store i32 %16, ptr %19, align 4, !tbaa !12
  %20 = tail call noundef i32 @_Z5whichPKv(ptr noundef %0) #9
  %21 = getelementptr inbounds nuw i8, ptr %19, i64 4
  store i32 %20, ptr %21, align 4, !tbaa !12
  %22 = call noundef i32 @_Z5whichPKv(ptr noundef nonnull %3) #9
  %23 = getelementptr inbounds nuw i8, ptr %19, i64 8
  store i32 %22, ptr %23, align 4, !tbaa !12
  call void @llvm.lifetime.end.p0(ptr nonnull %3) #8
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #5

; Function Attrs: convergent nocallback nounwind
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #6

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x() #3

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #7

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind memory(argmem: readwrite) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { convergent mustprogress noinline norecurse nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #5 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #6 = { convergent nocallback nounwind }
attributes #7 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #8 = { nounwind }
attributes #9 = { nounwind "uniform-work-group-size" }

!llvm.module.flags = !{!0, !1}
!llvm.ident = !{!2}
!llvm.errno.tbaa = !{!3}

!0 = !{i32 4, !"nvvm-reflect-ftz", i32 0}
!1 = !{i32 7, !"frame-pointer", i32 2}
!2 = !{!"Homebrew clang version 23.1.5"}
!3 = !{!4, !5, i64 0}
!4 = !{!"__libc_errno", !5, i64 0}
!5 = !{!"int", !6, i64 0}
!6 = !{!"omnipotent char", !7, i64 0}
!7 = !{!"Simple C++ TBAA"}
!8 = !{!9, !9, i64 0}
!9 = !{!"float", !6, i64 0}
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!5, !5, i64 0}
