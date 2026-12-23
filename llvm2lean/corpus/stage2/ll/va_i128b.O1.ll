; ModuleID = 'src/va_i128b.c'
source_filename = "src/va_i128b.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i64 (i32, ...) @f(i32 poison, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i128 noundef 368934881474191032330, i32 noundef 5)
  %conv = trunc i64 %call to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define internal i64 @f(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #4
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %gp_offset = load i32, ptr %ap, align 16
  %fits_in_gp = icmp ult i32 %gp_offset, 41
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %entry
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %1 = zext nneg i32 %gp_offset to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %3 = add nuw nsw i32 %gp_offset, 8
  store i32 %3, ptr %ap, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %entry
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area = load ptr, ptr %overflow_arg_area_p, align 8
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %vaarg.addr = phi ptr [ %2, %vaarg.in_reg ], [ %overflow_arg_area, %vaarg.in_mem ]
  %4 = load i32, ptr %vaarg.addr, align 4, !tbaa !9
  %gp_offset4 = load i32, ptr %ap, align 16
  %fits_in_gp5 = icmp ult i32 %gp_offset4, 41
  br i1 %fits_in_gp5, label %vaarg.in_reg6, label %vaarg.in_mem8

vaarg.in_reg6:                                    ; preds = %vaarg.end
  %5 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area7 = load ptr, ptr %5, align 16
  %6 = zext nneg i32 %gp_offset4 to i64
  %7 = getelementptr i8, ptr %reg_save_area7, i64 %6
  %8 = add nuw nsw i32 %gp_offset4, 8
  store i32 %8, ptr %ap, align 16
  br label %vaarg.end12

vaarg.in_mem8:                                    ; preds = %vaarg.end
  %overflow_arg_area_p9 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area10 = load ptr, ptr %overflow_arg_area_p9, align 8
  %overflow_arg_area.next11 = getelementptr i8, ptr %overflow_arg_area10, i64 8
  store ptr %overflow_arg_area.next11, ptr %overflow_arg_area_p9, align 8
  br label %vaarg.end12

vaarg.end12:                                      ; preds = %vaarg.in_mem8, %vaarg.in_reg6
  %vaarg.addr13 = phi ptr [ %7, %vaarg.in_reg6 ], [ %overflow_arg_area10, %vaarg.in_mem8 ]
  %9 = load i32, ptr %vaarg.addr13, align 4, !tbaa !9
  %gp_offset17 = load i32, ptr %ap, align 16
  %fits_in_gp18 = icmp ult i32 %gp_offset17, 41
  br i1 %fits_in_gp18, label %vaarg.in_reg19, label %vaarg.in_mem21

vaarg.in_reg19:                                   ; preds = %vaarg.end12
  %10 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area20 = load ptr, ptr %10, align 16
  %11 = zext nneg i32 %gp_offset17 to i64
  %12 = getelementptr i8, ptr %reg_save_area20, i64 %11
  %13 = add nuw nsw i32 %gp_offset17, 8
  store i32 %13, ptr %ap, align 16
  br label %vaarg.end25

vaarg.in_mem21:                                   ; preds = %vaarg.end12
  %overflow_arg_area_p22 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area23 = load ptr, ptr %overflow_arg_area_p22, align 8
  %overflow_arg_area.next24 = getelementptr i8, ptr %overflow_arg_area23, i64 8
  store ptr %overflow_arg_area.next24, ptr %overflow_arg_area_p22, align 8
  br label %vaarg.end25

vaarg.end25:                                      ; preds = %vaarg.in_mem21, %vaarg.in_reg19
  %vaarg.addr26 = phi ptr [ %12, %vaarg.in_reg19 ], [ %overflow_arg_area23, %vaarg.in_mem21 ]
  %14 = load i32, ptr %vaarg.addr26, align 4, !tbaa !9
  %gp_offset30 = load i32, ptr %ap, align 16
  %fits_in_gp31 = icmp ult i32 %gp_offset30, 41
  br i1 %fits_in_gp31, label %vaarg.in_reg32, label %vaarg.in_mem34

vaarg.in_reg32:                                   ; preds = %vaarg.end25
  %15 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area33 = load ptr, ptr %15, align 16
  %16 = zext nneg i32 %gp_offset30 to i64
  %17 = getelementptr i8, ptr %reg_save_area33, i64 %16
  %18 = add nuw nsw i32 %gp_offset30, 8
  store i32 %18, ptr %ap, align 16
  br label %vaarg.end38

vaarg.in_mem34:                                   ; preds = %vaarg.end25
  %overflow_arg_area_p35 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area36 = load ptr, ptr %overflow_arg_area_p35, align 8
  %overflow_arg_area.next37 = getelementptr i8, ptr %overflow_arg_area36, i64 8
  store ptr %overflow_arg_area.next37, ptr %overflow_arg_area_p35, align 8
  br label %vaarg.end38

vaarg.end38:                                      ; preds = %vaarg.in_mem34, %vaarg.in_reg32
  %vaarg.addr39 = phi ptr [ %17, %vaarg.in_reg32 ], [ %overflow_arg_area36, %vaarg.in_mem34 ]
  %19 = load i32, ptr %vaarg.addr39, align 4, !tbaa !9
  %gp_offset43 = load i32, ptr %ap, align 16
  %fits_in_gp44 = icmp ult i32 %gp_offset43, 33
  br i1 %fits_in_gp44, label %vaarg.in_reg45, label %vaarg.in_mem47

vaarg.in_reg45:                                   ; preds = %vaarg.end38
  %20 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area46 = load ptr, ptr %20, align 16
  %21 = zext nneg i32 %gp_offset43 to i64
  %22 = getelementptr i8, ptr %reg_save_area46, i64 %21
  %tmp.0.copyload = load i128, ptr %22, align 8
  %23 = add nuw nsw i32 %gp_offset43, 16
  store i32 %23, ptr %ap, align 16
  %extract.t80 = trunc i128 %tmp.0.copyload to i64
  %extract82 = lshr i128 %tmp.0.copyload, 64
  %extract.t83 = trunc nuw i128 %extract82 to i64
  br label %vaarg.end51

vaarg.in_mem47:                                   ; preds = %vaarg.end38
  %overflow_arg_area_p48 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area49 = load ptr, ptr %overflow_arg_area_p48, align 8
  %24 = getelementptr inbounds nuw i8, ptr %overflow_arg_area49, i64 15
  %overflow_arg_area49.aligned = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %24, i64 -16)
  %overflow_arg_area.next50 = getelementptr i8, ptr %overflow_arg_area49.aligned, i64 16
  store ptr %overflow_arg_area.next50, ptr %overflow_arg_area_p48, align 8
  %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47 = load i128, ptr %overflow_arg_area49.aligned, align 16, !tbaa !10
  %extract.t = trunc i128 %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47 to i64
  %extract = lshr i128 %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47, 64
  %extract.t81 = trunc nuw i128 %extract to i64
  br label %vaarg.end51

vaarg.end51:                                      ; preds = %vaarg.in_mem47, %vaarg.in_reg45
  %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47.sink79.off0 = phi i64 [ %extract.t, %vaarg.in_mem47 ], [ %extract.t80, %vaarg.in_reg45 ]
  %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47.sink79.off64 = phi i64 [ %extract.t81, %vaarg.in_mem47 ], [ %extract.t83, %vaarg.in_reg45 ]
  %gp_offset55 = load i32, ptr %ap, align 16
  %fits_in_gp56 = icmp ult i32 %gp_offset55, 41
  br i1 %fits_in_gp56, label %vaarg.in_reg57, label %vaarg.in_mem59

vaarg.in_reg57:                                   ; preds = %vaarg.end51
  %25 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area58 = load ptr, ptr %25, align 16
  %26 = zext nneg i32 %gp_offset55 to i64
  %27 = getelementptr i8, ptr %reg_save_area58, i64 %26
  %28 = add nuw nsw i32 %gp_offset55, 8
  store i32 %28, ptr %ap, align 16
  br label %vaarg.end63

vaarg.in_mem59:                                   ; preds = %vaarg.end51
  %overflow_arg_area_p60 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area61 = load ptr, ptr %overflow_arg_area_p60, align 8
  %overflow_arg_area.next62 = getelementptr i8, ptr %overflow_arg_area61, i64 8
  store ptr %overflow_arg_area.next62, ptr %overflow_arg_area_p60, align 8
  br label %vaarg.end63

vaarg.end63:                                      ; preds = %vaarg.in_mem59, %vaarg.in_reg57
  %vaarg.addr64 = phi ptr [ %27, %vaarg.in_reg57 ], [ %overflow_arg_area61, %vaarg.in_mem59 ]
  %conv40 = sext i32 %19 to i64
  %conv27 = sext i32 %14 to i64
  %conv14 = sext i32 %9 to i64
  %conv = sext i32 %4 to i64
  %29 = load i32, ptr %vaarg.addr64, align 4, !tbaa !9
  %conv65 = sext i32 %29 to i64
  call void @llvm.va_end.p0(ptr %ap)
  %add = add nsw i64 %conv14, %conv
  %add67 = add nsw i64 %add, %conv27
  %add68 = add nsw i64 %add67, %conv40
  %add70 = add nsw i64 %add68, %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47.sink79.off0
  %add72 = add nsw i64 %add70, %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47.sink79.off64
  %add73 = add nsw i64 %add72, %conv65
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #4
  ret i64 %add73
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #3 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nounwind }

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
!11 = !{!"__int128", !7, i64 0}
