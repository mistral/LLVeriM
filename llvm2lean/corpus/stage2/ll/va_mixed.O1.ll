; ModuleID = 'src/va_mixed.c'
source_filename = "src/va_mixed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: nofree norecurse nosync nounwind uwtable
define dso_local range(i32 -250, 251) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  %c = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #3
  store i32 5, ptr %a, align 4, !tbaa !9
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #3
  store i32 7, ptr %b, align 4, !tbaa !9
  call void @llvm.lifetime.start.p0(ptr nonnull %c) #3
  store i32 11, ptr %c, align 4, !tbaa !9
  %call = call i64 (i32, ...) @mix(i32 poison, i32 noundef 1, double noundef 5.000000e-01, i64 noundef 2, ptr noundef nonnull %a, i32 noundef 3, double noundef 1.500000e+00, i64 noundef 4, ptr noundef nonnull %b, i32 noundef 6, double noundef 2.500000e+00, i64 noundef 8, ptr noundef nonnull %c)
  %rem = srem i64 %call, 251
  %conv = trunc nsw i64 %rem to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %c) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #3
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nofree norecurse nosync nounwind uwtable
define internal i64 @mix(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #3
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %fp_offset_p = getelementptr inbounds nuw i8, ptr %ap, i64 4
  %ap.promoted = load i32, ptr %ap, align 16
  %fp_offset_p.promoted = load i32, ptr %fp_offset_p, align 4
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p6 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area_p20 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area_p33 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  br label %for.body

for.cond.cleanup:                                 ; preds = %vaarg.end36
  call void @llvm.va_end.p0(ptr %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret i64 %add39

for.body:                                         ; preds = %entry, %vaarg.end36
  %overflow_arg_area60 = phi ptr [ %overflow_arg_area_p.promoted, %entry ], [ %overflow_arg_area56, %vaarg.end36 ]
  %i.055 = phi i32 [ 0, %entry ], [ %inc, %vaarg.end36 ]
  %s.054 = phi i64 [ 0, %entry ], [ %add39, %vaarg.end36 ]
  %gp_offset284753 = phi i32 [ %ap.promoted, %entry ], [ %gp_offset2848, %vaarg.end36 ]
  %fp_offset5152 = phi i32 [ %fp_offset_p.promoted, %entry ], [ %fp_offset50, %vaarg.end36 ]
  %fits_in_gp = icmp ult i32 %gp_offset284753, 41
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %for.body
  %1 = zext nneg i32 %gp_offset284753 to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %3 = add nuw nsw i32 %gp_offset284753, 8
  store i32 %3, ptr %ap, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %for.body
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area60, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %overflow_arg_area59 = phi ptr [ %overflow_arg_area60, %vaarg.in_reg ], [ %overflow_arg_area.next, %vaarg.in_mem ]
  %gp_offset2846 = phi i32 [ %3, %vaarg.in_reg ], [ %gp_offset284753, %vaarg.in_mem ]
  %vaarg.addr = phi ptr [ %2, %vaarg.in_reg ], [ %overflow_arg_area60, %vaarg.in_mem ]
  %4 = load i32, ptr %vaarg.addr, align 4, !tbaa !9
  %conv = sext i32 %4 to i64
  %add = add nsw i64 %s.054, %conv
  %fits_in_fp = icmp ult i32 %fp_offset5152, 161
  br i1 %fits_in_fp, label %vaarg.in_reg3, label %vaarg.in_mem5

vaarg.in_reg3:                                    ; preds = %vaarg.end
  %5 = zext nneg i32 %fp_offset5152 to i64
  %6 = getelementptr i8, ptr %reg_save_area, i64 %5
  %7 = add nuw nsw i32 %fp_offset5152, 16
  store i32 %7, ptr %fp_offset_p, align 4
  br label %vaarg.end9

vaarg.in_mem5:                                    ; preds = %vaarg.end
  %overflow_arg_area.next8 = getelementptr i8, ptr %overflow_arg_area59, i64 8
  store ptr %overflow_arg_area.next8, ptr %overflow_arg_area_p6, align 8
  br label %vaarg.end9

vaarg.end9:                                       ; preds = %vaarg.in_mem5, %vaarg.in_reg3
  %overflow_arg_area58 = phi ptr [ %overflow_arg_area59, %vaarg.in_reg3 ], [ %overflow_arg_area.next8, %vaarg.in_mem5 ]
  %fp_offset50 = phi i32 [ %7, %vaarg.in_reg3 ], [ %fp_offset5152, %vaarg.in_mem5 ]
  %vaarg.addr10 = phi ptr [ %6, %vaarg.in_reg3 ], [ %overflow_arg_area59, %vaarg.in_mem5 ]
  %8 = load double, ptr %vaarg.addr10, align 8, !tbaa !10
  %mul = fmul double %8, 2.000000e+00
  %conv11 = fptosi double %mul to i64
  %add12 = add nsw i64 %add, %conv11
  %fits_in_gp16 = icmp ult i32 %gp_offset2846, 41
  br i1 %fits_in_gp16, label %vaarg.in_reg17, label %vaarg.in_mem19

vaarg.in_reg17:                                   ; preds = %vaarg.end9
  %9 = zext nneg i32 %gp_offset2846 to i64
  %10 = getelementptr i8, ptr %reg_save_area, i64 %9
  %11 = add nuw nsw i32 %gp_offset2846, 8
  store i32 %11, ptr %ap, align 16
  br label %vaarg.end23

vaarg.in_mem19:                                   ; preds = %vaarg.end9
  %overflow_arg_area.next22 = getelementptr i8, ptr %overflow_arg_area58, i64 8
  store ptr %overflow_arg_area.next22, ptr %overflow_arg_area_p20, align 8
  br label %vaarg.end23

vaarg.end23:                                      ; preds = %vaarg.in_mem19, %vaarg.in_reg17
  %overflow_arg_area57 = phi ptr [ %overflow_arg_area58, %vaarg.in_reg17 ], [ %overflow_arg_area.next22, %vaarg.in_mem19 ]
  %gp_offset2849 = phi i32 [ %11, %vaarg.in_reg17 ], [ %gp_offset2846, %vaarg.in_mem19 ]
  %vaarg.addr24 = phi ptr [ %10, %vaarg.in_reg17 ], [ %overflow_arg_area58, %vaarg.in_mem19 ]
  %12 = load i64, ptr %vaarg.addr24, align 8, !tbaa !12
  %add25 = add nsw i64 %add12, %12
  %fits_in_gp29 = icmp ult i32 %gp_offset2849, 41
  br i1 %fits_in_gp29, label %vaarg.in_reg30, label %vaarg.in_mem32

vaarg.in_reg30:                                   ; preds = %vaarg.end23
  %13 = zext nneg i32 %gp_offset2849 to i64
  %14 = getelementptr i8, ptr %reg_save_area, i64 %13
  %15 = add nuw nsw i32 %gp_offset2849, 8
  store i32 %15, ptr %ap, align 16
  br label %vaarg.end36

vaarg.in_mem32:                                   ; preds = %vaarg.end23
  %overflow_arg_area.next35 = getelementptr i8, ptr %overflow_arg_area57, i64 8
  store ptr %overflow_arg_area.next35, ptr %overflow_arg_area_p33, align 8
  br label %vaarg.end36

vaarg.end36:                                      ; preds = %vaarg.in_mem32, %vaarg.in_reg30
  %overflow_arg_area56 = phi ptr [ %overflow_arg_area57, %vaarg.in_reg30 ], [ %overflow_arg_area.next35, %vaarg.in_mem32 ]
  %gp_offset2848 = phi i32 [ %15, %vaarg.in_reg30 ], [ %gp_offset2849, %vaarg.in_mem32 ]
  %vaarg.addr37 = phi ptr [ %14, %vaarg.in_reg30 ], [ %overflow_arg_area57, %vaarg.in_mem32 ]
  %16 = load ptr, ptr %vaarg.addr37, align 8, !tbaa !14
  %17 = load i32, ptr %16, align 4, !tbaa !9
  %conv38 = sext i32 %17 to i64
  %add39 = add nsw i64 %add25, %conv38
  %inc = add nuw nsw i32 %i.055, 1
  %exitcond.not = icmp eq i32 %inc, 3
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !17
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #2

attributes #0 = { nofree norecurse nosync nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #3 = { nounwind }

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
!9 = !{!6, !6, i64 0}
!10 = !{!11, !11, i64 0}
!11 = !{!"double", !7, i64 0}
!12 = !{!13, !13, i64 0}
!13 = !{!"long", !7, i64 0}
!14 = !{!15, !15, i64 0}
!15 = !{!"p1 int", !16, i64 0}
!16 = !{!"any pointer", !7, i64 0}
!17 = distinct !{!17, !18, !19}
!18 = !{!"llvm.loop.mustprogress"}
!19 = !{!"llvm.loop.unroll.disable"}
