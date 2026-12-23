; ModuleID = 'k07_local_const.cu'
source_filename = "k07_local_const.cu"
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@coef = dso_local addrspace(4) externally_initialized constant [8 x float] [float 1.000000e+00, float 2.000000e+00, float 3.000000e+00, float 4.000000e+00, float 5.000000e+00, float 6.000000e+00, float 7.000000e+00, float 8.000000e+00], align 4
@g_counter = dso_local addrspace(1) externally_initialized global i32 0, align 4
@llvm.compiler.used = appending global [2 x ptr] [ptr addrspacecast (ptr addrspace(4) @coef to ptr), ptr addrspacecast (ptr addrspace(1) @g_counter to ptr)], section "llvm.metadata"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read)
define dso_local noundef float @_Z4polyPKffi(ptr nofree noundef readonly captures(none) %0, float noundef %1, i32 noundef %2) local_unnamed_addr #0 {
  %4 = icmp sgt i32 %2, 0
  br i1 %4, label %5, label %25

5:                                                ; preds = %3
  %6 = and i32 %2, 3
  %7 = icmp eq i32 %6, 0
  br i1 %7, label %20, label %8

8:                                                ; preds = %5, %8
  %9 = phi i32 [ %12, %8 ], [ %2, %5 ]
  %10 = phi float [ %17, %8 ], [ 0.000000e+00, %5 ]
  %11 = phi i32 [ %18, %8 ], [ 0, %5 ]
  %12 = add nsw i32 %9, -1
  %13 = fmul contract float %1, %10
  %14 = zext nneg i32 %12 to i64
  %15 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %14
  %16 = load float, ptr %15, align 4, !tbaa !8
  %17 = fadd contract float %13, %16
  %18 = add i32 %11, 1
  %19 = icmp eq i32 %18, %6
  br i1 %19, label %20, label %8, !llvm.loop !10

20:                                               ; preds = %8, %5
  %21 = phi i32 [ %2, %5 ], [ %12, %8 ]
  %22 = phi float [ 0.000000e+00, %5 ], [ %17, %8 ]
  %23 = phi float [ poison, %5 ], [ %17, %8 ]
  %24 = icmp ult i32 %2, 4
  br i1 %24, label %25, label %27

25:                                               ; preds = %20, %27, %3
  %26 = phi float [ 0.000000e+00, %3 ], [ %23, %20 ], [ %53, %27 ]
  ret float %26

27:                                               ; preds = %20, %27
  %28 = phi i32 [ %48, %27 ], [ %21, %20 ]
  %29 = phi float [ %53, %27 ], [ %22, %20 ]
  %30 = fmul contract float %1, %29
  %31 = sext i32 %28 to i64
  %32 = getelementptr [4 x i8], ptr %0, i64 %31
  %33 = getelementptr i8, ptr %32, i64 -4
  %34 = load float, ptr %33, align 4, !tbaa !8
  %35 = fadd contract float %30, %34
  %36 = fmul contract float %1, %35
  %37 = sext i32 %28 to i64
  %38 = getelementptr [4 x i8], ptr %0, i64 %37
  %39 = getelementptr i8, ptr %38, i64 -8
  %40 = load float, ptr %39, align 4, !tbaa !8
  %41 = fadd contract float %36, %40
  %42 = add nsw i32 %28, -3
  %43 = fmul contract float %1, %41
  %44 = zext nneg i32 %42 to i64
  %45 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %44
  %46 = load float, ptr %45, align 4, !tbaa !8
  %47 = fadd contract float %43, %46
  %48 = add nsw i32 %28, -4
  %49 = fmul contract float %1, %47
  %50 = zext nneg i32 %48 to i64
  %51 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %50
  %52 = load float, ptr %51, align 4, !tbaa !8
  %53 = fadd contract float %49, %52
  %54 = icmp sgt i32 %28, 4
  br i1 %54, label %27, label %25, !llvm.loop !12
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none)
define dso_local ptx_kernel void @_Z10localconstPKfPfPKi(ptr nofree noundef readonly captures(none) %0, ptr nofree noundef writeonly captures(none) %1, ptr nofree noundef readonly captures(none) %2) local_unnamed_addr #2 {
  %4 = alloca [32 x float], align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %4) #4
  %5 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %6 = shl nuw nsw i32 %5, 5
  br label %22

7:                                                ; preds = %22
  %8 = zext nneg i32 %5 to i64
  %9 = getelementptr inbounds nuw [4 x i8], ptr %2, i64 %8
  %10 = load i32, ptr %9, align 4, !tbaa !14
  %11 = and i32 %10, 31
  %12 = zext nneg i32 %11 to i64
  %13 = getelementptr inbounds nuw [4 x i8], ptr %4, i64 %12
  %14 = load float, ptr %13, align 4, !tbaa !8
  %15 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %8
  %16 = load float, ptr %15, align 4, !tbaa !8
  %17 = tail call contract noundef float @_Z4polyPKffi(ptr noundef addrspacecast (ptr addrspace(4) @coef to ptr), float noundef %16, i32 noundef 8) #5
  %18 = fadd contract float %14, %17
  %19 = call contract noundef float @_Z4polyPKffi(ptr noundef nonnull %4, float noundef 1.000000e+00, i32 noundef 32) #5
  %20 = fadd contract float %18, %19
  %21 = getelementptr inbounds nuw [4 x i8], ptr %1, i64 %8
  store float %20, ptr %21, align 4, !tbaa !8
  store i32 1, ptr addrspacecast (ptr addrspace(1) @g_counter to ptr), align 4, !tbaa !14
  call void @llvm.lifetime.end.p0(ptr nonnull %4) #4
  ret void

22:                                               ; preds = %22, %3
  %23 = phi i32 [ 0, %3 ], [ %47, %22 ]
  %24 = add nuw nsw i32 %23, %6
  %25 = zext nneg i32 %24 to i64
  %26 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %25
  %27 = load float, ptr %26, align 4, !tbaa !8
  %28 = and i32 %23, 6
  %29 = zext nneg i32 %28 to i64
  %30 = getelementptr inbounds nuw [4 x i8], ptr addrspacecast (ptr addrspace(4) @coef to ptr), i64 %29
  %31 = load float, ptr %30, align 4, !tbaa !8
  %32 = fmul contract float %27, %31
  %33 = zext nneg i32 %23 to i64
  %34 = getelementptr inbounds nuw [4 x i8], ptr %4, i64 %33
  store float %32, ptr %34, align 4, !tbaa !8
  %35 = or disjoint i32 %23, 1
  %36 = add nuw nsw i32 %35, %6
  %37 = zext nneg i32 %36 to i64
  %38 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %37
  %39 = load float, ptr %38, align 4, !tbaa !8
  %40 = and i32 %35, 7
  %41 = zext nneg i32 %40 to i64
  %42 = getelementptr inbounds nuw [4 x i8], ptr addrspacecast (ptr addrspace(4) @coef to ptr), i64 %41
  %43 = load float, ptr %42, align 4, !tbaa !8
  %44 = fmul contract float %39, %43
  %45 = zext nneg i32 %35 to i64
  %46 = getelementptr inbounds nuw [4 x i8], ptr %4, i64 %45
  store float %44, ptr %46, align 4, !tbaa !8
  %47 = add nuw nsw i32 %23, 2
  %48 = icmp eq i32 %47, 32
  br i1 %48, label %7, label %22, !llvm.loop !15
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x() #3

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nounwind }
attributes #5 = { nounwind "uniform-work-group-size" }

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
!11 = !{!"llvm.loop.unroll.disable"}
!12 = distinct !{!12, !13}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{!5, !5, i64 0}
!15 = distinct !{!15, !13}
