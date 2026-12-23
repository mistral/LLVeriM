; ModuleID = 'src/va_double.c'
source_filename = "src/va_double.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call double (i32, ...) @sumd(i32 poison, double noundef 1.000000e+00, double noundef 2.000000e+00, double noundef 3.000000e+00, double noundef 4.000000e+00, double noundef 5.000000e+00, double noundef 6.000000e+00, double noundef 7.000000e+00, double noundef 8.000000e+00, double noundef 9.000000e+00, double noundef 1.050000e+01)
  %conv = fptosi double %call to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define internal double @sumd(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #3
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %fp_offset_p = getelementptr inbounds nuw i8, ptr %ap, i64 4
  %fp_offset_p.promoted = load i32, ptr %fp_offset_p, align 4
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  %fits_in_fp = icmp ult i32 %fp_offset_p.promoted, 161
  br i1 %fits_in_fp, label %vaarg.end, label %vaarg.end.thread

vaarg.end.thread:                                 ; preds = %entry
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area_p.promoted, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  %1 = load double, ptr %overflow_arg_area_p.promoted, align 8, !tbaa !9
  br label %vaarg.end.1.thread

vaarg.end:                                        ; preds = %entry
  %2 = zext nneg i32 %fp_offset_p.promoted to i64
  %3 = getelementptr i8, ptr %reg_save_area, i64 %2
  %4 = add nuw nsw i32 %fp_offset_p.promoted, 16
  store i32 %4, ptr %fp_offset_p, align 4
  %5 = load double, ptr %3, align 8, !tbaa !9
  %fits_in_fp.1 = icmp ult i32 %fp_offset_p.promoted, 145
  br i1 %fits_in_fp.1, label %vaarg.end.1, label %vaarg.end.1.thread

vaarg.end.1.thread:                               ; preds = %vaarg.end, %vaarg.end.thread
  %6 = phi double [ %1, %vaarg.end.thread ], [ %5, %vaarg.end ]
  %overflow_arg_area1017 = phi ptr [ %overflow_arg_area.next, %vaarg.end.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end ]
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area1017, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  %7 = load double, ptr %overflow_arg_area1017, align 8, !tbaa !9
  br label %vaarg.end.2.thread

vaarg.end.1:                                      ; preds = %vaarg.end
  %8 = zext nneg i32 %4 to i64
  %9 = getelementptr i8, ptr %reg_save_area, i64 %8
  %10 = add nuw nsw i32 %fp_offset_p.promoted, 32
  store i32 %10, ptr %fp_offset_p, align 4
  %11 = load double, ptr %9, align 8, !tbaa !9
  %fits_in_fp.2 = icmp ult i32 %fp_offset_p.promoted, 129
  br i1 %fits_in_fp.2, label %vaarg.end.2, label %vaarg.end.2.thread

vaarg.end.2.thread:                               ; preds = %vaarg.end.1, %vaarg.end.1.thread
  %12 = phi double [ %7, %vaarg.end.1.thread ], [ %11, %vaarg.end.1 ]
  %overflow_arg_area10.123 = phi ptr [ %overflow_arg_area.next.1, %vaarg.end.1.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.1 ]
  %13 = phi double [ %6, %vaarg.end.1.thread ], [ %5, %vaarg.end.1 ]
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area10.123, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  %14 = load double, ptr %overflow_arg_area10.123, align 8, !tbaa !9
  br label %vaarg.end.3.thread

vaarg.end.2:                                      ; preds = %vaarg.end.1
  %15 = zext nneg i32 %10 to i64
  %16 = getelementptr i8, ptr %reg_save_area, i64 %15
  %17 = add nuw nsw i32 %fp_offset_p.promoted, 48
  store i32 %17, ptr %fp_offset_p, align 4
  %18 = load double, ptr %16, align 8, !tbaa !9
  %fits_in_fp.3 = icmp ult i32 %fp_offset_p.promoted, 113
  br i1 %fits_in_fp.3, label %vaarg.end.3, label %vaarg.end.3.thread

vaarg.end.3.thread:                               ; preds = %vaarg.end.2, %vaarg.end.2.thread
  %19 = phi double [ %14, %vaarg.end.2.thread ], [ %18, %vaarg.end.2 ]
  %overflow_arg_area10.229 = phi ptr [ %overflow_arg_area.next.2, %vaarg.end.2.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.2 ]
  %20 = phi double [ %13, %vaarg.end.2.thread ], [ %5, %vaarg.end.2 ]
  %21 = phi double [ %12, %vaarg.end.2.thread ], [ %11, %vaarg.end.2 ]
  %overflow_arg_area.next.3 = getelementptr i8, ptr %overflow_arg_area10.229, i64 8
  store ptr %overflow_arg_area.next.3, ptr %overflow_arg_area_p, align 8
  %22 = load double, ptr %overflow_arg_area10.229, align 8, !tbaa !9
  br label %vaarg.end.4.thread

vaarg.end.3:                                      ; preds = %vaarg.end.2
  %23 = zext nneg i32 %17 to i64
  %24 = getelementptr i8, ptr %reg_save_area, i64 %23
  %25 = add nuw nsw i32 %fp_offset_p.promoted, 64
  store i32 %25, ptr %fp_offset_p, align 4
  %26 = load double, ptr %24, align 8, !tbaa !9
  %fits_in_fp.4 = icmp ult i32 %fp_offset_p.promoted, 97
  br i1 %fits_in_fp.4, label %vaarg.end.4, label %vaarg.end.4.thread

vaarg.end.4.thread:                               ; preds = %vaarg.end.3, %vaarg.end.3.thread
  %27 = phi double [ %22, %vaarg.end.3.thread ], [ %26, %vaarg.end.3 ]
  %overflow_arg_area10.335 = phi ptr [ %overflow_arg_area.next.3, %vaarg.end.3.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.3 ]
  %28 = phi double [ %21, %vaarg.end.3.thread ], [ %11, %vaarg.end.3 ]
  %29 = phi double [ %20, %vaarg.end.3.thread ], [ %5, %vaarg.end.3 ]
  %30 = phi double [ %19, %vaarg.end.3.thread ], [ %18, %vaarg.end.3 ]
  %overflow_arg_area.next.4 = getelementptr i8, ptr %overflow_arg_area10.335, i64 8
  store ptr %overflow_arg_area.next.4, ptr %overflow_arg_area_p, align 8
  %31 = load double, ptr %overflow_arg_area10.335, align 8, !tbaa !9
  br label %vaarg.end.5.thread

vaarg.end.4:                                      ; preds = %vaarg.end.3
  %32 = zext nneg i32 %25 to i64
  %33 = getelementptr i8, ptr %reg_save_area, i64 %32
  %34 = add nuw nsw i32 %fp_offset_p.promoted, 80
  store i32 %34, ptr %fp_offset_p, align 4
  %35 = load double, ptr %33, align 8, !tbaa !9
  %fits_in_fp.5 = icmp ult i32 %fp_offset_p.promoted, 81
  br i1 %fits_in_fp.5, label %vaarg.end.5, label %vaarg.end.5.thread

vaarg.end.5.thread:                               ; preds = %vaarg.end.4, %vaarg.end.4.thread
  %36 = phi double [ %31, %vaarg.end.4.thread ], [ %35, %vaarg.end.4 ]
  %overflow_arg_area10.441 = phi ptr [ %overflow_arg_area.next.4, %vaarg.end.4.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.4 ]
  %37 = phi double [ %30, %vaarg.end.4.thread ], [ %18, %vaarg.end.4 ]
  %38 = phi double [ %29, %vaarg.end.4.thread ], [ %5, %vaarg.end.4 ]
  %39 = phi double [ %28, %vaarg.end.4.thread ], [ %11, %vaarg.end.4 ]
  %40 = phi double [ %27, %vaarg.end.4.thread ], [ %26, %vaarg.end.4 ]
  %overflow_arg_area.next.5 = getelementptr i8, ptr %overflow_arg_area10.441, i64 8
  store ptr %overflow_arg_area.next.5, ptr %overflow_arg_area_p, align 8
  %41 = load double, ptr %overflow_arg_area10.441, align 8, !tbaa !9
  br label %vaarg.end.6.thread

vaarg.end.5:                                      ; preds = %vaarg.end.4
  %42 = zext nneg i32 %34 to i64
  %43 = getelementptr i8, ptr %reg_save_area, i64 %42
  %44 = add nuw nsw i32 %fp_offset_p.promoted, 96
  store i32 %44, ptr %fp_offset_p, align 4
  %45 = load double, ptr %43, align 8, !tbaa !9
  %fits_in_fp.6 = icmp ult i32 %fp_offset_p.promoted, 65
  br i1 %fits_in_fp.6, label %vaarg.end.6, label %vaarg.end.6.thread

vaarg.end.6.thread:                               ; preds = %vaarg.end.5, %vaarg.end.5.thread
  %46 = phi double [ %41, %vaarg.end.5.thread ], [ %45, %vaarg.end.5 ]
  %overflow_arg_area10.547 = phi ptr [ %overflow_arg_area.next.5, %vaarg.end.5.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.5 ]
  %47 = phi double [ %40, %vaarg.end.5.thread ], [ %26, %vaarg.end.5 ]
  %48 = phi double [ %39, %vaarg.end.5.thread ], [ %11, %vaarg.end.5 ]
  %49 = phi double [ %38, %vaarg.end.5.thread ], [ %5, %vaarg.end.5 ]
  %50 = phi double [ %37, %vaarg.end.5.thread ], [ %18, %vaarg.end.5 ]
  %51 = phi double [ %36, %vaarg.end.5.thread ], [ %35, %vaarg.end.5 ]
  %overflow_arg_area.next.6 = getelementptr i8, ptr %overflow_arg_area10.547, i64 8
  store ptr %overflow_arg_area.next.6, ptr %overflow_arg_area_p, align 8
  %52 = load double, ptr %overflow_arg_area10.547, align 8, !tbaa !9
  br label %vaarg.end.7.thread

vaarg.end.6:                                      ; preds = %vaarg.end.5
  %53 = zext nneg i32 %44 to i64
  %54 = getelementptr i8, ptr %reg_save_area, i64 %53
  %55 = add nuw nsw i32 %fp_offset_p.promoted, 112
  store i32 %55, ptr %fp_offset_p, align 4
  %56 = load double, ptr %54, align 8, !tbaa !9
  %fits_in_fp.7 = icmp ult i32 %fp_offset_p.promoted, 49
  br i1 %fits_in_fp.7, label %vaarg.end.7, label %vaarg.end.7.thread

vaarg.end.7.thread:                               ; preds = %vaarg.end.6, %vaarg.end.6.thread
  %57 = phi double [ %52, %vaarg.end.6.thread ], [ %56, %vaarg.end.6 ]
  %overflow_arg_area10.653 = phi ptr [ %overflow_arg_area.next.6, %vaarg.end.6.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.6 ]
  %58 = phi double [ %51, %vaarg.end.6.thread ], [ %35, %vaarg.end.6 ]
  %59 = phi double [ %50, %vaarg.end.6.thread ], [ %18, %vaarg.end.6 ]
  %60 = phi double [ %49, %vaarg.end.6.thread ], [ %5, %vaarg.end.6 ]
  %61 = phi double [ %48, %vaarg.end.6.thread ], [ %11, %vaarg.end.6 ]
  %62 = phi double [ %47, %vaarg.end.6.thread ], [ %26, %vaarg.end.6 ]
  %63 = phi double [ %46, %vaarg.end.6.thread ], [ %45, %vaarg.end.6 ]
  %overflow_arg_area.next.7 = getelementptr i8, ptr %overflow_arg_area10.653, i64 8
  store ptr %overflow_arg_area.next.7, ptr %overflow_arg_area_p, align 8
  %64 = load double, ptr %overflow_arg_area10.653, align 8, !tbaa !9
  br label %vaarg.end.8.thread

vaarg.end.7:                                      ; preds = %vaarg.end.6
  %65 = zext nneg i32 %55 to i64
  %66 = getelementptr i8, ptr %reg_save_area, i64 %65
  %67 = or disjoint i32 %fp_offset_p.promoted, 128
  store i32 %67, ptr %fp_offset_p, align 4
  %68 = load double, ptr %66, align 8, !tbaa !9
  %fits_in_fp.8 = icmp samesign ult i32 %67, 161
  br i1 %fits_in_fp.8, label %vaarg.end.8, label %vaarg.end.8.thread

vaarg.end.8.thread:                               ; preds = %vaarg.end.7, %vaarg.end.7.thread
  %69 = phi double [ %64, %vaarg.end.7.thread ], [ %68, %vaarg.end.7 ]
  %overflow_arg_area10.759 = phi ptr [ %overflow_arg_area.next.7, %vaarg.end.7.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.7 ]
  %70 = phi double [ %63, %vaarg.end.7.thread ], [ %45, %vaarg.end.7 ]
  %71 = phi double [ %62, %vaarg.end.7.thread ], [ %26, %vaarg.end.7 ]
  %72 = phi double [ %61, %vaarg.end.7.thread ], [ %11, %vaarg.end.7 ]
  %73 = phi double [ %60, %vaarg.end.7.thread ], [ %5, %vaarg.end.7 ]
  %74 = phi double [ %59, %vaarg.end.7.thread ], [ %18, %vaarg.end.7 ]
  %75 = phi double [ %58, %vaarg.end.7.thread ], [ %35, %vaarg.end.7 ]
  %76 = phi double [ %57, %vaarg.end.7.thread ], [ %56, %vaarg.end.7 ]
  %overflow_arg_area.next.8 = getelementptr i8, ptr %overflow_arg_area10.759, i64 8
  store ptr %overflow_arg_area.next.8, ptr %overflow_arg_area_p, align 8
  %77 = load double, ptr %overflow_arg_area10.759, align 8, !tbaa !9
  br label %vaarg.in_mem.9

vaarg.end.8:                                      ; preds = %vaarg.end.7
  %78 = zext nneg i32 %67 to i64
  %79 = getelementptr i8, ptr %reg_save_area, i64 %78
  %80 = add nuw nsw i32 %fp_offset_p.promoted, 144
  store i32 %80, ptr %fp_offset_p, align 4
  %81 = load double, ptr %79, align 8, !tbaa !9
  %fits_in_fp.9 = icmp ult i32 %fp_offset_p.promoted, 17
  br i1 %fits_in_fp.9, label %vaarg.in_reg.9, label %vaarg.in_mem.9

vaarg.in_mem.9:                                   ; preds = %vaarg.end.8.thread, %vaarg.end.8
  %82 = phi double [ %77, %vaarg.end.8.thread ], [ %81, %vaarg.end.8 ]
  %overflow_arg_area10.865 = phi ptr [ %overflow_arg_area.next.8, %vaarg.end.8.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.8 ]
  %83 = phi double [ %76, %vaarg.end.8.thread ], [ %56, %vaarg.end.8 ]
  %84 = phi double [ %75, %vaarg.end.8.thread ], [ %35, %vaarg.end.8 ]
  %85 = phi double [ %74, %vaarg.end.8.thread ], [ %18, %vaarg.end.8 ]
  %86 = phi double [ %73, %vaarg.end.8.thread ], [ %5, %vaarg.end.8 ]
  %87 = phi double [ %72, %vaarg.end.8.thread ], [ %11, %vaarg.end.8 ]
  %88 = phi double [ %71, %vaarg.end.8.thread ], [ %26, %vaarg.end.8 ]
  %89 = phi double [ %70, %vaarg.end.8.thread ], [ %45, %vaarg.end.8 ]
  %90 = phi double [ %69, %vaarg.end.8.thread ], [ %68, %vaarg.end.8 ]
  %overflow_arg_area.next.9 = getelementptr i8, ptr %overflow_arg_area10.865, i64 8
  store ptr %overflow_arg_area.next.9, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.9

vaarg.in_reg.9:                                   ; preds = %vaarg.end.8
  %91 = zext nneg i32 %80 to i64
  %92 = getelementptr i8, ptr %reg_save_area, i64 %91
  %93 = or disjoint i32 %fp_offset_p.promoted, 160
  store i32 %93, ptr %fp_offset_p, align 4
  br label %vaarg.end.9

vaarg.end.9:                                      ; preds = %vaarg.in_reg.9, %vaarg.in_mem.9
  %94 = phi double [ %81, %vaarg.in_reg.9 ], [ %82, %vaarg.in_mem.9 ]
  %95 = phi double [ %56, %vaarg.in_reg.9 ], [ %83, %vaarg.in_mem.9 ]
  %96 = phi double [ %35, %vaarg.in_reg.9 ], [ %84, %vaarg.in_mem.9 ]
  %97 = phi double [ %18, %vaarg.in_reg.9 ], [ %85, %vaarg.in_mem.9 ]
  %98 = phi double [ %5, %vaarg.in_reg.9 ], [ %86, %vaarg.in_mem.9 ]
  %99 = phi double [ %11, %vaarg.in_reg.9 ], [ %87, %vaarg.in_mem.9 ]
  %100 = phi double [ %26, %vaarg.in_reg.9 ], [ %88, %vaarg.in_mem.9 ]
  %101 = phi double [ %45, %vaarg.in_reg.9 ], [ %89, %vaarg.in_mem.9 ]
  %102 = phi double [ %68, %vaarg.in_reg.9 ], [ %90, %vaarg.in_mem.9 ]
  %vaarg.addr.9 = phi ptr [ %92, %vaarg.in_reg.9 ], [ %overflow_arg_area10.865, %vaarg.in_mem.9 ]
  %add = fadd double %98, 0.000000e+00
  %add.1 = fadd double %add, %99
  %add.2 = fadd double %add.1, %97
  %add.3 = fadd double %add.2, %100
  %add.4 = fadd double %add.3, %96
  %add.5 = fadd double %add.4, %101
  %add.6 = fadd double %add.5, %95
  %add.7 = fadd double %add.6, %102
  %add.8 = fadd double %add.7, %94
  %103 = load double, ptr %vaarg.addr.9, align 8, !tbaa !9
  %add.9 = fadd double %add.8, %103
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret double %add.9
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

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
!9 = !{!10, !10, i64 0}
!10 = !{!"double", !7, i64 0}
