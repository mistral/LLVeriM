; ModuleID = 'k02_tiled_matmul.cu'
source_filename = "k02_tiled_matmul.cu"
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@_ZZ6matmulPKfS0_PfiE2As = internal unnamed_addr addrspace(3) global [16 x [16 x float]] undef, align 4
@_ZZ6matmulPKfS0_PfiE2Bs = internal unnamed_addr addrspace(3) global [16 x [16 x float]] undef, align 4

; Function Attrs: convergent mustprogress noinline norecurse nounwind
define dso_local ptx_kernel void @_Z6matmulPKfS0_Pfi(ptr nofree noundef readonly captures(none) %0, ptr nofree noundef readonly captures(none) %1, ptr nofree noundef writeonly captures(none) %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %6 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.tid.y()
  %7 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.ctaid.y()
  %8 = shl nuw nsw i32 %7, 4
  %9 = add nuw nsw i32 %8, %6
  %10 = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %11 = shl i32 %10, 4
  %12 = add i32 %11, %5
  %13 = icmp sgt i32 %3, 0
  br i1 %13, label %14, label %56

14:                                               ; preds = %4
  %15 = icmp samesign ult i32 %9, %3
  %16 = mul nuw nsw i32 %3, %9
  %17 = add nuw i32 %16, %5
  %18 = zext nneg i32 %6 to i64
  %19 = getelementptr inbounds nuw [64 x i8], ptr addrspacecast (ptr addrspace(3) @_ZZ6matmulPKfS0_PfiE2As to ptr), i64 %18
  %20 = zext nneg i32 %5 to i64
  %21 = getelementptr inbounds nuw [4 x i8], ptr %19, i64 %20
  %22 = icmp slt i32 %12, %3
  %23 = getelementptr inbounds nuw [64 x i8], ptr addrspacecast (ptr addrspace(3) @_ZZ6matmulPKfS0_PfiE2Bs to ptr), i64 %18
  %24 = getelementptr inbounds nuw [4 x i8], ptr %23, i64 %20
  %25 = getelementptr inbounds nuw [4 x i8], ptr addrspacecast (ptr addrspace(3) @_ZZ6matmulPKfS0_PfiE2Bs to ptr), i64 %20
  %26 = getelementptr inbounds nuw i8, ptr %19, i64 4
  %27 = getelementptr inbounds nuw i8, ptr %25, i64 64
  %28 = getelementptr inbounds nuw i8, ptr %19, i64 8
  %29 = getelementptr inbounds nuw i8, ptr %25, i64 128
  %30 = getelementptr inbounds nuw i8, ptr %19, i64 12
  %31 = getelementptr inbounds nuw i8, ptr %25, i64 192
  %32 = getelementptr inbounds nuw i8, ptr %19, i64 16
  %33 = getelementptr inbounds nuw i8, ptr %25, i64 256
  %34 = getelementptr inbounds nuw i8, ptr %19, i64 20
  %35 = getelementptr inbounds nuw i8, ptr %25, i64 320
  %36 = getelementptr inbounds nuw i8, ptr %19, i64 24
  %37 = getelementptr inbounds nuw i8, ptr %25, i64 384
  %38 = getelementptr inbounds nuw i8, ptr %19, i64 28
  %39 = getelementptr inbounds nuw i8, ptr %25, i64 448
  %40 = getelementptr inbounds nuw i8, ptr %19, i64 32
  %41 = getelementptr inbounds nuw i8, ptr %25, i64 512
  %42 = getelementptr inbounds nuw i8, ptr %19, i64 36
  %43 = getelementptr inbounds nuw i8, ptr %25, i64 576
  %44 = getelementptr inbounds nuw i8, ptr %19, i64 40
  %45 = getelementptr inbounds nuw i8, ptr %25, i64 640
  %46 = getelementptr inbounds nuw i8, ptr %19, i64 44
  %47 = getelementptr inbounds nuw i8, ptr %25, i64 704
  %48 = getelementptr inbounds nuw i8, ptr %19, i64 48
  %49 = getelementptr inbounds nuw i8, ptr %25, i64 768
  %50 = getelementptr inbounds nuw i8, ptr %19, i64 52
  %51 = getelementptr inbounds nuw i8, ptr %25, i64 832
  %52 = getelementptr inbounds nuw i8, ptr %19, i64 56
  %53 = getelementptr inbounds nuw i8, ptr %25, i64 896
  %54 = getelementptr inbounds nuw i8, ptr %19, i64 60
  %55 = getelementptr inbounds nuw i8, ptr %25, i64 960
  br label %61

56:                                               ; preds = %83, %4
  %57 = phi float [ 0.000000e+00, %4 ], [ %148, %83 ]
  %58 = icmp slt i32 %9, %3
  %59 = icmp slt i32 %12, %3
  %60 = and i1 %58, %59
  br i1 %60, label %151, label %156

61:                                               ; preds = %14, %83
  %62 = phi i32 [ 0, %14 ], [ %149, %83 ]
  %63 = phi float [ 0.000000e+00, %14 ], [ %148, %83 ]
  %64 = add nuw nsw i32 %62, %5
  %65 = icmp slt i32 %64, %3
  %66 = select i1 %15, i1 %65, i1 false
  br i1 %66, label %67, label %72

67:                                               ; preds = %61
  %68 = add i32 %17, %62
  %69 = sext i32 %68 to i64
  %70 = getelementptr inbounds [4 x i8], ptr %0, i64 %69
  %71 = load float, ptr %70, align 4, !tbaa !8
  br label %72

72:                                               ; preds = %61, %67
  %73 = phi contract float [ %71, %67 ], [ 0.000000e+00, %61 ]
  store float %73, ptr %21, align 4, !tbaa !8
  br i1 %22, label %74, label %83

74:                                               ; preds = %72
  %75 = add nuw nsw i32 %62, %6
  %76 = icmp slt i32 %75, %3
  br i1 %76, label %77, label %83

77:                                               ; preds = %74
  %78 = mul nuw nsw i32 %75, %3
  %79 = add nsw i32 %78, %12
  %80 = sext i32 %79 to i64
  %81 = getelementptr inbounds [4 x i8], ptr %1, i64 %80
  %82 = load float, ptr %81, align 4, !tbaa !8
  br label %83

83:                                               ; preds = %72, %74, %77
  %84 = phi contract float [ %82, %77 ], [ 0.000000e+00, %74 ], [ 0.000000e+00, %72 ]
  store float %84, ptr %24, align 4, !tbaa !8
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %85 = load float, ptr %19, align 4, !tbaa !8
  %86 = load float, ptr %25, align 4, !tbaa !8
  %87 = fmul contract float %85, %86
  %88 = fadd contract float %63, %87
  %89 = load float, ptr %26, align 4, !tbaa !8
  %90 = load float, ptr %27, align 4, !tbaa !8
  %91 = fmul contract float %89, %90
  %92 = fadd contract float %88, %91
  %93 = load float, ptr %28, align 4, !tbaa !8
  %94 = load float, ptr %29, align 4, !tbaa !8
  %95 = fmul contract float %93, %94
  %96 = fadd contract float %92, %95
  %97 = load float, ptr %30, align 4, !tbaa !8
  %98 = load float, ptr %31, align 4, !tbaa !8
  %99 = fmul contract float %97, %98
  %100 = fadd contract float %96, %99
  %101 = load float, ptr %32, align 4, !tbaa !8
  %102 = load float, ptr %33, align 4, !tbaa !8
  %103 = fmul contract float %101, %102
  %104 = fadd contract float %100, %103
  %105 = load float, ptr %34, align 4, !tbaa !8
  %106 = load float, ptr %35, align 4, !tbaa !8
  %107 = fmul contract float %105, %106
  %108 = fadd contract float %104, %107
  %109 = load float, ptr %36, align 4, !tbaa !8
  %110 = load float, ptr %37, align 4, !tbaa !8
  %111 = fmul contract float %109, %110
  %112 = fadd contract float %108, %111
  %113 = load float, ptr %38, align 4, !tbaa !8
  %114 = load float, ptr %39, align 4, !tbaa !8
  %115 = fmul contract float %113, %114
  %116 = fadd contract float %112, %115
  %117 = load float, ptr %40, align 4, !tbaa !8
  %118 = load float, ptr %41, align 4, !tbaa !8
  %119 = fmul contract float %117, %118
  %120 = fadd contract float %116, %119
  %121 = load float, ptr %42, align 4, !tbaa !8
  %122 = load float, ptr %43, align 4, !tbaa !8
  %123 = fmul contract float %121, %122
  %124 = fadd contract float %120, %123
  %125 = load float, ptr %44, align 4, !tbaa !8
  %126 = load float, ptr %45, align 4, !tbaa !8
  %127 = fmul contract float %125, %126
  %128 = fadd contract float %124, %127
  %129 = load float, ptr %46, align 4, !tbaa !8
  %130 = load float, ptr %47, align 4, !tbaa !8
  %131 = fmul contract float %129, %130
  %132 = fadd contract float %128, %131
  %133 = load float, ptr %48, align 4, !tbaa !8
  %134 = load float, ptr %49, align 4, !tbaa !8
  %135 = fmul contract float %133, %134
  %136 = fadd contract float %132, %135
  %137 = load float, ptr %50, align 4, !tbaa !8
  %138 = load float, ptr %51, align 4, !tbaa !8
  %139 = fmul contract float %137, %138
  %140 = fadd contract float %136, %139
  %141 = load float, ptr %52, align 4, !tbaa !8
  %142 = load float, ptr %53, align 4, !tbaa !8
  %143 = fmul contract float %141, %142
  %144 = fadd contract float %140, %143
  %145 = load float, ptr %54, align 4, !tbaa !8
  %146 = load float, ptr %55, align 4, !tbaa !8
  %147 = fmul contract float %145, %146
  %148 = fadd contract float %144, %147
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %149 = add nuw nsw i32 %62, 16
  %150 = icmp slt i32 %149, %3
  br i1 %150, label %61, label %56, !llvm.loop !10

151:                                              ; preds = %56
  %152 = mul nsw i32 %3, %9
  %153 = add nsw i32 %152, %12
  %154 = sext i32 %153 to i64
  %155 = getelementptr inbounds [4 x i8], ptr %2, i64 %154
  store float %57, ptr %155, align 4, !tbaa !8
  br label %156

156:                                              ; preds = %151, %56
  ret void
}

; Function Attrs: convergent nocallback nounwind
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x() #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.y() #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 65535) i32 @llvm.nvvm.read.ptx.sreg.ctaid.y() #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 2147483647) i32 @llvm.nvvm.read.ptx.sreg.ctaid.x() #2

attributes #0 = { convergent mustprogress noinline norecurse nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="sm_80" "target-features"="+ptx80,+sm_80" "uniform-work-group-size" }
attributes #1 = { convergent nocallback nounwind }
attributes #2 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }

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
