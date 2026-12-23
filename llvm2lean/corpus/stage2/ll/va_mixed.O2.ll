; ModuleID = 'src/va_mixed.c'
source_filename = "src/va_mixed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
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

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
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
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  %fits_in_gp = icmp ult i32 %ap.promoted, 41
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %entry
  %1 = zext nneg i32 %ap.promoted to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %3 = add nuw nsw i32 %ap.promoted, 8
  store i32 %3, ptr %ap, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %entry
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area_p.promoted, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %overflow_arg_area59 = phi ptr [ %overflow_arg_area_p.promoted, %vaarg.in_reg ], [ %overflow_arg_area.next, %vaarg.in_mem ]
  %gp_offset28.pr49 = phi i32 [ %3, %vaarg.in_reg ], [ %ap.promoted, %vaarg.in_mem ]
  %vaarg.addr = phi ptr [ %2, %vaarg.in_reg ], [ %overflow_arg_area_p.promoted, %vaarg.in_mem ]
  %4 = load i32, ptr %vaarg.addr, align 4, !tbaa !9
  %fits_in_fp = icmp ult i32 %fp_offset_p.promoted, 161
  br i1 %fits_in_fp, label %vaarg.in_reg3, label %vaarg.in_mem5

vaarg.in_reg3:                                    ; preds = %vaarg.end
  %5 = zext nneg i32 %fp_offset_p.promoted to i64
  %6 = getelementptr i8, ptr %reg_save_area, i64 %5
  %7 = add nuw nsw i32 %fp_offset_p.promoted, 16
  store i32 %7, ptr %fp_offset_p, align 4
  br label %vaarg.end9

vaarg.in_mem5:                                    ; preds = %vaarg.end
  %overflow_arg_area.next8 = getelementptr i8, ptr %overflow_arg_area59, i64 8
  store ptr %overflow_arg_area.next8, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end9

vaarg.end9:                                       ; preds = %vaarg.in_mem5, %vaarg.in_reg3
  %overflow_arg_area58 = phi ptr [ %overflow_arg_area59, %vaarg.in_reg3 ], [ %overflow_arg_area.next8, %vaarg.in_mem5 ]
  %fp_offset50 = phi i32 [ %7, %vaarg.in_reg3 ], [ %fp_offset_p.promoted, %vaarg.in_mem5 ]
  %vaarg.addr10 = phi ptr [ %6, %vaarg.in_reg3 ], [ %overflow_arg_area59, %vaarg.in_mem5 ]
  %8 = load double, ptr %vaarg.addr10, align 8, !tbaa !10
  %fits_in_gp16 = icmp ult i32 %gp_offset28.pr49, 41
  br i1 %fits_in_gp16, label %vaarg.end23, label %vaarg.end23.thread

vaarg.end23.thread:                               ; preds = %vaarg.end9
  %overflow_arg_area.next22 = getelementptr i8, ptr %overflow_arg_area58, i64 8
  store ptr %overflow_arg_area.next22, ptr %overflow_arg_area_p, align 8
  %9 = load i64, ptr %overflow_arg_area58, align 8, !tbaa !12
  br label %vaarg.end36.thread

vaarg.end23:                                      ; preds = %vaarg.end9
  %10 = zext nneg i32 %gp_offset28.pr49 to i64
  %11 = getelementptr i8, ptr %reg_save_area, i64 %10
  %12 = add nuw nsw i32 %gp_offset28.pr49, 8
  store i32 %12, ptr %ap, align 16
  %13 = load i64, ptr %11, align 8, !tbaa !12
  %fits_in_gp29 = icmp ult i32 %gp_offset28.pr49, 33
  br i1 %fits_in_gp29, label %vaarg.end36, label %vaarg.end36.thread

vaarg.end36.thread:                               ; preds = %vaarg.end23, %vaarg.end23.thread
  %14 = phi i64 [ %9, %vaarg.end23.thread ], [ %13, %vaarg.end23 ]
  %gp_offset28.pr4870 = phi i32 [ %gp_offset28.pr49, %vaarg.end23.thread ], [ %12, %vaarg.end23 ]
  %overflow_arg_area5769 = phi ptr [ %overflow_arg_area.next22, %vaarg.end23.thread ], [ %overflow_arg_area58, %vaarg.end23 ]
  %overflow_arg_area.next35 = getelementptr i8, ptr %overflow_arg_area5769, i64 8
  store ptr %overflow_arg_area.next35, ptr %overflow_arg_area_p, align 8
  %15 = load ptr, ptr %overflow_arg_area5769, align 8, !tbaa !14
  %16 = load i32, ptr %15, align 4, !tbaa !9
  br label %vaarg.in_mem.1

vaarg.end36:                                      ; preds = %vaarg.end23
  %17 = zext nneg i32 %12 to i64
  %18 = getelementptr i8, ptr %reg_save_area, i64 %17
  %19 = add nuw nsw i32 %gp_offset28.pr49, 16
  store i32 %19, ptr %ap, align 16
  %20 = load ptr, ptr %18, align 8, !tbaa !14
  %21 = load i32, ptr %20, align 4, !tbaa !9
  %fits_in_gp.1 = icmp ult i32 %gp_offset28.pr49, 25
  br i1 %fits_in_gp.1, label %vaarg.in_reg.1, label %vaarg.in_mem.1

vaarg.in_mem.1:                                   ; preds = %vaarg.end36.thread, %vaarg.end36
  %22 = phi i32 [ %16, %vaarg.end36.thread ], [ %21, %vaarg.end36 ]
  %gp_offset28.pr4776 = phi i32 [ %gp_offset28.pr4870, %vaarg.end36.thread ], [ %19, %vaarg.end36 ]
  %overflow_arg_area5675 = phi ptr [ %overflow_arg_area.next35, %vaarg.end36.thread ], [ %overflow_arg_area58, %vaarg.end36 ]
  %23 = phi i64 [ %14, %vaarg.end36.thread ], [ %13, %vaarg.end36 ]
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area5675, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.1

vaarg.in_reg.1:                                   ; preds = %vaarg.end36
  %24 = zext nneg i32 %19 to i64
  %25 = getelementptr i8, ptr %reg_save_area, i64 %24
  %26 = add nuw nsw i32 %gp_offset28.pr49, 24
  store i32 %26, ptr %ap, align 16
  br label %vaarg.end.1

vaarg.end.1:                                      ; preds = %vaarg.in_reg.1, %vaarg.in_mem.1
  %27 = phi i32 [ %21, %vaarg.in_reg.1 ], [ %22, %vaarg.in_mem.1 ]
  %28 = phi i64 [ %13, %vaarg.in_reg.1 ], [ %23, %vaarg.in_mem.1 ]
  %overflow_arg_area59.1 = phi ptr [ %overflow_arg_area58, %vaarg.in_reg.1 ], [ %overflow_arg_area.next.1, %vaarg.in_mem.1 ]
  %gp_offset28.pr49.1 = phi i32 [ %26, %vaarg.in_reg.1 ], [ %gp_offset28.pr4776, %vaarg.in_mem.1 ]
  %vaarg.addr.1 = phi ptr [ %25, %vaarg.in_reg.1 ], [ %overflow_arg_area5675, %vaarg.in_mem.1 ]
  %29 = load i32, ptr %vaarg.addr.1, align 4, !tbaa !9
  %fits_in_fp.1 = icmp ult i32 %fp_offset50, 161
  br i1 %fits_in_fp.1, label %vaarg.in_reg3.1, label %vaarg.in_mem5.1

vaarg.in_mem5.1:                                  ; preds = %vaarg.end.1
  %overflow_arg_area.next8.1 = getelementptr i8, ptr %overflow_arg_area59.1, i64 8
  store ptr %overflow_arg_area.next8.1, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end9.1

vaarg.in_reg3.1:                                  ; preds = %vaarg.end.1
  %30 = zext nneg i32 %fp_offset50 to i64
  %31 = getelementptr i8, ptr %reg_save_area, i64 %30
  %32 = add nuw nsw i32 %fp_offset50, 16
  store i32 %32, ptr %fp_offset_p, align 4
  br label %vaarg.end9.1

vaarg.end9.1:                                     ; preds = %vaarg.in_reg3.1, %vaarg.in_mem5.1
  %overflow_arg_area58.1 = phi ptr [ %overflow_arg_area59.1, %vaarg.in_reg3.1 ], [ %overflow_arg_area.next8.1, %vaarg.in_mem5.1 ]
  %fp_offset50.1 = phi i32 [ %32, %vaarg.in_reg3.1 ], [ %fp_offset50, %vaarg.in_mem5.1 ]
  %vaarg.addr10.1 = phi ptr [ %31, %vaarg.in_reg3.1 ], [ %overflow_arg_area59.1, %vaarg.in_mem5.1 ]
  %33 = load double, ptr %vaarg.addr10.1, align 8, !tbaa !10
  %fits_in_gp16.1 = icmp ult i32 %gp_offset28.pr49.1, 41
  br i1 %fits_in_gp16.1, label %vaarg.end23.1, label %vaarg.end23.1.thread

vaarg.end23.1.thread:                             ; preds = %vaarg.end9.1
  %overflow_arg_area.next22.1 = getelementptr i8, ptr %overflow_arg_area58.1, i64 8
  store ptr %overflow_arg_area.next22.1, ptr %overflow_arg_area_p, align 8
  %34 = load i64, ptr %overflow_arg_area58.1, align 8, !tbaa !12
  br label %vaarg.in_mem32.1

vaarg.end23.1:                                    ; preds = %vaarg.end9.1
  %35 = zext nneg i32 %gp_offset28.pr49.1 to i64
  %36 = getelementptr i8, ptr %reg_save_area, i64 %35
  %37 = add nuw nsw i32 %gp_offset28.pr49.1, 8
  store i32 %37, ptr %ap, align 16
  %38 = icmp samesign ult i32 %gp_offset28.pr49.1, 33
  %39 = load i64, ptr %36, align 8, !tbaa !12
  br i1 %38, label %vaarg.in_reg30.1, label %vaarg.in_mem32.1

vaarg.in_mem32.1:                                 ; preds = %vaarg.end23.1.thread, %vaarg.end23.1
  %40 = phi i64 [ %34, %vaarg.end23.1.thread ], [ %39, %vaarg.end23.1 ]
  %overflow_arg_area57.180 = phi ptr [ %overflow_arg_area.next22.1, %vaarg.end23.1.thread ], [ %overflow_arg_area58.1, %vaarg.end23.1 ]
  %overflow_arg_area.next35.1 = getelementptr i8, ptr %overflow_arg_area57.180, i64 8
  store ptr %overflow_arg_area.next35.1, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.2

vaarg.in_reg30.1:                                 ; preds = %vaarg.end23.1
  %41 = getelementptr i8, ptr %reg_save_area, i64 40
  store i32 48, ptr %ap, align 16
  br label %vaarg.end.2

vaarg.end.2:                                      ; preds = %vaarg.in_reg30.1, %vaarg.in_mem32.1
  %42 = phi i64 [ %39, %vaarg.in_reg30.1 ], [ %40, %vaarg.in_mem32.1 ]
  %overflow_arg_area56.1 = phi ptr [ %overflow_arg_area58.1, %vaarg.in_reg30.1 ], [ %overflow_arg_area.next35.1, %vaarg.in_mem32.1 ]
  %vaarg.addr37.1 = phi ptr [ %41, %vaarg.in_reg30.1 ], [ %overflow_arg_area57.180, %vaarg.in_mem32.1 ]
  %43 = load ptr, ptr %vaarg.addr37.1, align 8, !tbaa !14
  %44 = load i32, ptr %43, align 4, !tbaa !9
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area56.1, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  %45 = load i32, ptr %overflow_arg_area56.1, align 4, !tbaa !9
  %fits_in_fp.2 = icmp ult i32 %fp_offset50.1, 161
  br i1 %fits_in_fp.2, label %vaarg.in_reg3.2, label %vaarg.in_mem5.2

vaarg.in_mem5.2:                                  ; preds = %vaarg.end.2
  %overflow_arg_area.next8.2 = getelementptr i8, ptr %overflow_arg_area56.1, i64 16
  store ptr %overflow_arg_area.next8.2, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end36.2

vaarg.in_reg3.2:                                  ; preds = %vaarg.end.2
  %46 = zext nneg i32 %fp_offset50.1 to i64
  %47 = getelementptr i8, ptr %reg_save_area, i64 %46
  %48 = add nuw nsw i32 %fp_offset50.1, 16
  store i32 %48, ptr %fp_offset_p, align 4
  br label %vaarg.end36.2

vaarg.end36.2:                                    ; preds = %vaarg.in_reg3.2, %vaarg.in_mem5.2
  %overflow_arg_area58.2 = phi ptr [ %overflow_arg_area.next.2, %vaarg.in_reg3.2 ], [ %overflow_arg_area.next8.2, %vaarg.in_mem5.2 ]
  %vaarg.addr10.2 = phi ptr [ %47, %vaarg.in_reg3.2 ], [ %overflow_arg_area.next.2, %vaarg.in_mem5.2 ]
  %49 = load double, ptr %vaarg.addr10.2, align 8, !tbaa !10
  %overflow_arg_area.next22.2 = getelementptr i8, ptr %overflow_arg_area58.2, i64 8
  store ptr %overflow_arg_area.next22.2, ptr %overflow_arg_area_p, align 8
  %50 = load i64, ptr %overflow_arg_area58.2, align 8, !tbaa !12
  %overflow_arg_area.next35.2 = getelementptr i8, ptr %overflow_arg_area58.2, i64 16
  store ptr %overflow_arg_area.next35.2, ptr %overflow_arg_area_p, align 8
  %conv = sext i32 %4 to i64
  %mul = fmul double %8, 2.000000e+00
  %conv11 = fptosi double %mul to i64
  %add12 = add nsw i64 %conv, %conv11
  %add25 = add nsw i64 %add12, %28
  %conv38 = sext i32 %27 to i64
  %add39 = add nsw i64 %add25, %conv38
  %conv.1 = sext i32 %29 to i64
  %add.1 = add nsw i64 %add39, %conv.1
  %mul.1 = fmul double %33, 2.000000e+00
  %conv11.1 = fptosi double %mul.1 to i64
  %add12.1 = add nsw i64 %add.1, %conv11.1
  %add25.1 = add nsw i64 %add12.1, %42
  %conv38.1 = sext i32 %44 to i64
  %add39.1 = add nsw i64 %add25.1, %conv38.1
  %conv.2 = sext i32 %45 to i64
  %add.2 = add nsw i64 %add39.1, %conv.2
  %mul.2 = fmul double %49, 2.000000e+00
  %conv11.2 = fptosi double %mul.2 to i64
  %add12.2 = add nsw i64 %add.2, %conv11.2
  %add25.2 = add nsw i64 %add12.2, %50
  %51 = load ptr, ptr %overflow_arg_area.next22.2, align 8, !tbaa !14
  %52 = load i32, ptr %51, align 4, !tbaa !9
  %conv38.2 = sext i32 %52 to i64
  %add39.2 = add nsw i64 %add25.2, %conv38.2
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret i64 %add39.2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #2

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
