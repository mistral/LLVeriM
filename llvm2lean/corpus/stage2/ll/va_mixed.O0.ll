; ModuleID = 'll/va_mixed.O0raw.ll'
source_filename = "src/va_mixed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  %c = alloca i32, align 4
  store i32 5, ptr %a, align 4
  store i32 7, ptr %b, align 4
  store i32 11, ptr %c, align 4
  %call = call i64 (i32, ...) @mix(i32 noundef 3, i32 noundef 1, double noundef 5.000000e-01, i64 noundef 2, ptr noundef %a, i32 noundef 3, double noundef 1.500000e+00, i64 noundef 4, ptr noundef %b, i32 noundef 6, double noundef 2.500000e+00, i64 noundef 8, ptr noundef %c)
  %rem = srem i64 %call, 251
  %conv = trunc i64 %rem to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define internal i64 @mix(i32 noundef %n, ...) #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  %arraydecay = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  call void @llvm.va_start.p0(ptr %arraydecay)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi i64 [ 0, %entry ], [ %add39, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %arraydecay1 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 0
  %gp_offset = load i32, ptr %gp_offset_p, align 16
  %fits_in_gp = icmp ule i32 %gp_offset, 40
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %for.body
  %0 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 3
  %reg_save_area = load ptr, ptr %0, align 16
  %1 = getelementptr i8, ptr %reg_save_area, i32 %gp_offset
  %2 = add i32 %gp_offset, 8
  store i32 %2, ptr %gp_offset_p, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %for.body
  %overflow_arg_area_p = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 2
  %overflow_arg_area = load ptr, ptr %overflow_arg_area_p, align 8
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area, i32 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %vaarg.addr = phi ptr [ %1, %vaarg.in_reg ], [ %overflow_arg_area, %vaarg.in_mem ]
  %3 = load i32, ptr %vaarg.addr, align 4
  %conv = sext i32 %3 to i64
  %add = add nsw i64 %s.0, %conv
  %arraydecay2 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %fp_offset_p = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 1
  %fp_offset = load i32, ptr %fp_offset_p, align 4
  %fits_in_fp = icmp ule i32 %fp_offset, 160
  br i1 %fits_in_fp, label %vaarg.in_reg3, label %vaarg.in_mem5

vaarg.in_reg3:                                    ; preds = %vaarg.end
  %4 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 3
  %reg_save_area4 = load ptr, ptr %4, align 16
  %5 = getelementptr i8, ptr %reg_save_area4, i32 %fp_offset
  %6 = add i32 %fp_offset, 16
  store i32 %6, ptr %fp_offset_p, align 4
  br label %vaarg.end9

vaarg.in_mem5:                                    ; preds = %vaarg.end
  %overflow_arg_area_p6 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 2
  %overflow_arg_area7 = load ptr, ptr %overflow_arg_area_p6, align 8
  %overflow_arg_area.next8 = getelementptr i8, ptr %overflow_arg_area7, i32 8
  store ptr %overflow_arg_area.next8, ptr %overflow_arg_area_p6, align 8
  br label %vaarg.end9

vaarg.end9:                                       ; preds = %vaarg.in_mem5, %vaarg.in_reg3
  %vaarg.addr10 = phi ptr [ %5, %vaarg.in_reg3 ], [ %overflow_arg_area7, %vaarg.in_mem5 ]
  %7 = load double, ptr %vaarg.addr10, align 8
  %mul = fmul double %7, 2.000000e+00
  %conv11 = fptosi double %mul to i64
  %add12 = add nsw i64 %add, %conv11
  %arraydecay13 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p14 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay13, i32 0, i32 0
  %gp_offset15 = load i32, ptr %gp_offset_p14, align 16
  %fits_in_gp16 = icmp ule i32 %gp_offset15, 40
  br i1 %fits_in_gp16, label %vaarg.in_reg17, label %vaarg.in_mem19

vaarg.in_reg17:                                   ; preds = %vaarg.end9
  %8 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay13, i32 0, i32 3
  %reg_save_area18 = load ptr, ptr %8, align 16
  %9 = getelementptr i8, ptr %reg_save_area18, i32 %gp_offset15
  %10 = add i32 %gp_offset15, 8
  store i32 %10, ptr %gp_offset_p14, align 16
  br label %vaarg.end23

vaarg.in_mem19:                                   ; preds = %vaarg.end9
  %overflow_arg_area_p20 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay13, i32 0, i32 2
  %overflow_arg_area21 = load ptr, ptr %overflow_arg_area_p20, align 8
  %overflow_arg_area.next22 = getelementptr i8, ptr %overflow_arg_area21, i32 8
  store ptr %overflow_arg_area.next22, ptr %overflow_arg_area_p20, align 8
  br label %vaarg.end23

vaarg.end23:                                      ; preds = %vaarg.in_mem19, %vaarg.in_reg17
  %vaarg.addr24 = phi ptr [ %9, %vaarg.in_reg17 ], [ %overflow_arg_area21, %vaarg.in_mem19 ]
  %11 = load i64, ptr %vaarg.addr24, align 8
  %add25 = add nsw i64 %add12, %11
  %arraydecay26 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p27 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay26, i32 0, i32 0
  %gp_offset28 = load i32, ptr %gp_offset_p27, align 16
  %fits_in_gp29 = icmp ule i32 %gp_offset28, 40
  br i1 %fits_in_gp29, label %vaarg.in_reg30, label %vaarg.in_mem32

vaarg.in_reg30:                                   ; preds = %vaarg.end23
  %12 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay26, i32 0, i32 3
  %reg_save_area31 = load ptr, ptr %12, align 16
  %13 = getelementptr i8, ptr %reg_save_area31, i32 %gp_offset28
  %14 = add i32 %gp_offset28, 8
  store i32 %14, ptr %gp_offset_p27, align 16
  br label %vaarg.end36

vaarg.in_mem32:                                   ; preds = %vaarg.end23
  %overflow_arg_area_p33 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay26, i32 0, i32 2
  %overflow_arg_area34 = load ptr, ptr %overflow_arg_area_p33, align 8
  %overflow_arg_area.next35 = getelementptr i8, ptr %overflow_arg_area34, i32 8
  store ptr %overflow_arg_area.next35, ptr %overflow_arg_area_p33, align 8
  br label %vaarg.end36

vaarg.end36:                                      ; preds = %vaarg.in_mem32, %vaarg.in_reg30
  %vaarg.addr37 = phi ptr [ %13, %vaarg.in_reg30 ], [ %overflow_arg_area34, %vaarg.in_mem32 ]
  %15 = load ptr, ptr %vaarg.addr37, align 8
  %16 = load i32, ptr %15, align 4
  %conv38 = sext i32 %16 to i64
  %add39 = add nsw i64 %add25, %conv38
  br label %for.inc

for.inc:                                          ; preds = %vaarg.end36
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arraydecay40 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  call void @llvm.va_end.p0(ptr %arraydecay40)
  ret i64 %s.0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
