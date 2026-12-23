; ModuleID = 'll/va_i128b.O0raw.ll'
source_filename = "src/va_i128b.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i64 (i32, ...) @f(i32 noundef 6, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i128 noundef 368934881474191032330, i32 noundef 5)
  %conv = trunc i64 %call to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define internal i64 @f(i32 noundef %n, ...) #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  %tmp = alloca i128, align 16
  %arraydecay = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  call void @llvm.va_start.p0(ptr %arraydecay)
  %arraydecay1 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 0
  %gp_offset = load i32, ptr %gp_offset_p, align 16
  %fits_in_gp = icmp ule i32 %gp_offset, 40
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %entry
  %0 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 3
  %reg_save_area = load ptr, ptr %0, align 16
  %1 = getelementptr i8, ptr %reg_save_area, i32 %gp_offset
  %2 = add i32 %gp_offset, 8
  store i32 %2, ptr %gp_offset_p, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %entry
  %overflow_arg_area_p = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay1, i32 0, i32 2
  %overflow_arg_area = load ptr, ptr %overflow_arg_area_p, align 8
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area, i32 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %vaarg.addr = phi ptr [ %1, %vaarg.in_reg ], [ %overflow_arg_area, %vaarg.in_mem ]
  %3 = load i32, ptr %vaarg.addr, align 4
  %conv = sext i32 %3 to i64
  %arraydecay2 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p3 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 0
  %gp_offset4 = load i32, ptr %gp_offset_p3, align 16
  %fits_in_gp5 = icmp ule i32 %gp_offset4, 40
  br i1 %fits_in_gp5, label %vaarg.in_reg6, label %vaarg.in_mem8

vaarg.in_reg6:                                    ; preds = %vaarg.end
  %4 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 3
  %reg_save_area7 = load ptr, ptr %4, align 16
  %5 = getelementptr i8, ptr %reg_save_area7, i32 %gp_offset4
  %6 = add i32 %gp_offset4, 8
  store i32 %6, ptr %gp_offset_p3, align 16
  br label %vaarg.end12

vaarg.in_mem8:                                    ; preds = %vaarg.end
  %overflow_arg_area_p9 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay2, i32 0, i32 2
  %overflow_arg_area10 = load ptr, ptr %overflow_arg_area_p9, align 8
  %overflow_arg_area.next11 = getelementptr i8, ptr %overflow_arg_area10, i32 8
  store ptr %overflow_arg_area.next11, ptr %overflow_arg_area_p9, align 8
  br label %vaarg.end12

vaarg.end12:                                      ; preds = %vaarg.in_mem8, %vaarg.in_reg6
  %vaarg.addr13 = phi ptr [ %5, %vaarg.in_reg6 ], [ %overflow_arg_area10, %vaarg.in_mem8 ]
  %7 = load i32, ptr %vaarg.addr13, align 4
  %conv14 = sext i32 %7 to i64
  %arraydecay15 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p16 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay15, i32 0, i32 0
  %gp_offset17 = load i32, ptr %gp_offset_p16, align 16
  %fits_in_gp18 = icmp ule i32 %gp_offset17, 40
  br i1 %fits_in_gp18, label %vaarg.in_reg19, label %vaarg.in_mem21

vaarg.in_reg19:                                   ; preds = %vaarg.end12
  %8 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay15, i32 0, i32 3
  %reg_save_area20 = load ptr, ptr %8, align 16
  %9 = getelementptr i8, ptr %reg_save_area20, i32 %gp_offset17
  %10 = add i32 %gp_offset17, 8
  store i32 %10, ptr %gp_offset_p16, align 16
  br label %vaarg.end25

vaarg.in_mem21:                                   ; preds = %vaarg.end12
  %overflow_arg_area_p22 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay15, i32 0, i32 2
  %overflow_arg_area23 = load ptr, ptr %overflow_arg_area_p22, align 8
  %overflow_arg_area.next24 = getelementptr i8, ptr %overflow_arg_area23, i32 8
  store ptr %overflow_arg_area.next24, ptr %overflow_arg_area_p22, align 8
  br label %vaarg.end25

vaarg.end25:                                      ; preds = %vaarg.in_mem21, %vaarg.in_reg19
  %vaarg.addr26 = phi ptr [ %9, %vaarg.in_reg19 ], [ %overflow_arg_area23, %vaarg.in_mem21 ]
  %11 = load i32, ptr %vaarg.addr26, align 4
  %conv27 = sext i32 %11 to i64
  %arraydecay28 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p29 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay28, i32 0, i32 0
  %gp_offset30 = load i32, ptr %gp_offset_p29, align 16
  %fits_in_gp31 = icmp ule i32 %gp_offset30, 40
  br i1 %fits_in_gp31, label %vaarg.in_reg32, label %vaarg.in_mem34

vaarg.in_reg32:                                   ; preds = %vaarg.end25
  %12 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay28, i32 0, i32 3
  %reg_save_area33 = load ptr, ptr %12, align 16
  %13 = getelementptr i8, ptr %reg_save_area33, i32 %gp_offset30
  %14 = add i32 %gp_offset30, 8
  store i32 %14, ptr %gp_offset_p29, align 16
  br label %vaarg.end38

vaarg.in_mem34:                                   ; preds = %vaarg.end25
  %overflow_arg_area_p35 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay28, i32 0, i32 2
  %overflow_arg_area36 = load ptr, ptr %overflow_arg_area_p35, align 8
  %overflow_arg_area.next37 = getelementptr i8, ptr %overflow_arg_area36, i32 8
  store ptr %overflow_arg_area.next37, ptr %overflow_arg_area_p35, align 8
  br label %vaarg.end38

vaarg.end38:                                      ; preds = %vaarg.in_mem34, %vaarg.in_reg32
  %vaarg.addr39 = phi ptr [ %13, %vaarg.in_reg32 ], [ %overflow_arg_area36, %vaarg.in_mem34 ]
  %15 = load i32, ptr %vaarg.addr39, align 4
  %conv40 = sext i32 %15 to i64
  %arraydecay41 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p42 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay41, i32 0, i32 0
  %gp_offset43 = load i32, ptr %gp_offset_p42, align 16
  %fits_in_gp44 = icmp ule i32 %gp_offset43, 32
  br i1 %fits_in_gp44, label %vaarg.in_reg45, label %vaarg.in_mem47

vaarg.in_reg45:                                   ; preds = %vaarg.end38
  %16 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay41, i32 0, i32 3
  %reg_save_area46 = load ptr, ptr %16, align 16
  %17 = getelementptr i8, ptr %reg_save_area46, i32 %gp_offset43
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %tmp, ptr align 8 %17, i64 16, i1 false)
  %18 = add i32 %gp_offset43, 16
  store i32 %18, ptr %gp_offset_p42, align 16
  br label %vaarg.end51

vaarg.in_mem47:                                   ; preds = %vaarg.end38
  %overflow_arg_area_p48 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay41, i32 0, i32 2
  %overflow_arg_area49 = load ptr, ptr %overflow_arg_area_p48, align 8
  %19 = getelementptr inbounds i8, ptr %overflow_arg_area49, i32 15
  %overflow_arg_area49.aligned = call ptr @llvm.ptrmask.p0.i64(ptr %19, i64 -16)
  %overflow_arg_area.next50 = getelementptr i8, ptr %overflow_arg_area49.aligned, i32 16
  store ptr %overflow_arg_area.next50, ptr %overflow_arg_area_p48, align 8
  br label %vaarg.end51

vaarg.end51:                                      ; preds = %vaarg.in_mem47, %vaarg.in_reg45
  %vaarg.addr52 = phi ptr [ %tmp, %vaarg.in_reg45 ], [ %overflow_arg_area49.aligned, %vaarg.in_mem47 ]
  %20 = load i128, ptr %vaarg.addr52, align 16
  %arraydecay53 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  %gp_offset_p54 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay53, i32 0, i32 0
  %gp_offset55 = load i32, ptr %gp_offset_p54, align 16
  %fits_in_gp56 = icmp ule i32 %gp_offset55, 40
  br i1 %fits_in_gp56, label %vaarg.in_reg57, label %vaarg.in_mem59

vaarg.in_reg57:                                   ; preds = %vaarg.end51
  %21 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay53, i32 0, i32 3
  %reg_save_area58 = load ptr, ptr %21, align 16
  %22 = getelementptr i8, ptr %reg_save_area58, i32 %gp_offset55
  %23 = add i32 %gp_offset55, 8
  store i32 %23, ptr %gp_offset_p54, align 16
  br label %vaarg.end63

vaarg.in_mem59:                                   ; preds = %vaarg.end51
  %overflow_arg_area_p60 = getelementptr inbounds nuw %struct.__va_list_tag, ptr %arraydecay53, i32 0, i32 2
  %overflow_arg_area61 = load ptr, ptr %overflow_arg_area_p60, align 8
  %overflow_arg_area.next62 = getelementptr i8, ptr %overflow_arg_area61, i32 8
  store ptr %overflow_arg_area.next62, ptr %overflow_arg_area_p60, align 8
  br label %vaarg.end63

vaarg.end63:                                      ; preds = %vaarg.in_mem59, %vaarg.in_reg57
  %vaarg.addr64 = phi ptr [ %22, %vaarg.in_reg57 ], [ %overflow_arg_area61, %vaarg.in_mem59 ]
  %24 = load i32, ptr %vaarg.addr64, align 4
  %conv65 = sext i32 %24 to i64
  %arraydecay66 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %ap, i64 0, i64 0
  call void @llvm.va_end.p0(ptr %arraydecay66)
  %add = add nsw i64 %conv, %conv14
  %add67 = add nsw i64 %add, %conv27
  %add68 = add nsw i64 %add67, %conv40
  %conv69 = trunc i128 %20 to i64
  %add70 = add nsw i64 %add68, %conv69
  %shr = ashr i128 %20, 64
  %conv71 = trunc i128 %shr to i64
  %add72 = add nsw i64 %add70, %conv71
  %add73 = add nsw i64 %add72, %conv65
  ret i64 %add73
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #3

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
