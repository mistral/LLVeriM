; ModuleID = 'src/varargs_sum.c'
source_filename = "src/varargs_sum.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

@.str = private unnamed_addr constant [8 x i8] c"%ld %f\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i64 (i32, ...) @sum(i32 poison, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5)
  %call1 = tail call double (i32, ...) @avg(i32 poison, double noundef 1.000000e+00, double noundef 2.000000e+00, double noundef 4.500000e+00)
  %call2 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i64 noundef %call, double noundef %call1)
  %conv = trunc i64 %call to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define internal range(i64 -10737418240, 10737418236) i64 @sum(i32 %n, ...) unnamed_addr #2 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #5
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %ap.promoted = load i32, ptr %ap, align 16
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  %fits_in_gp = icmp ult i32 %ap.promoted, 41
  br i1 %fits_in_gp, label %vaarg.end, label %vaarg.end.thread

vaarg.end.thread:                                 ; preds = %entry
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area_p.promoted, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  %1 = load i32, ptr %overflow_arg_area_p.promoted, align 4, !tbaa !9
  br label %vaarg.end.1.thread

vaarg.end:                                        ; preds = %entry
  %2 = zext nneg i32 %ap.promoted to i64
  %3 = getelementptr i8, ptr %reg_save_area, i64 %2
  %4 = add nuw nsw i32 %ap.promoted, 8
  store i32 %4, ptr %ap, align 16
  %5 = load i32, ptr %3, align 4, !tbaa !9
  %fits_in_gp.1 = icmp ult i32 %ap.promoted, 33
  br i1 %fits_in_gp.1, label %vaarg.end.1, label %vaarg.end.1.thread

vaarg.end.1.thread:                               ; preds = %vaarg.end, %vaarg.end.thread
  %6 = phi i32 [ %1, %vaarg.end.thread ], [ %5, %vaarg.end ]
  %overflow_arg_area1017 = phi ptr [ %overflow_arg_area.next, %vaarg.end.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end ]
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area1017, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  %7 = load i32, ptr %overflow_arg_area1017, align 4, !tbaa !9
  br label %vaarg.end.2.thread

vaarg.end.1:                                      ; preds = %vaarg.end
  %8 = zext nneg i32 %4 to i64
  %9 = getelementptr i8, ptr %reg_save_area, i64 %8
  %10 = add nuw nsw i32 %ap.promoted, 16
  store i32 %10, ptr %ap, align 16
  %11 = load i32, ptr %9, align 4, !tbaa !9
  %fits_in_gp.2 = icmp ult i32 %ap.promoted, 25
  br i1 %fits_in_gp.2, label %vaarg.end.2, label %vaarg.end.2.thread

vaarg.end.2.thread:                               ; preds = %vaarg.end.1, %vaarg.end.1.thread
  %12 = phi i32 [ %7, %vaarg.end.1.thread ], [ %11, %vaarg.end.1 ]
  %overflow_arg_area10.123 = phi ptr [ %overflow_arg_area.next.1, %vaarg.end.1.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.1 ]
  %13 = phi i32 [ %6, %vaarg.end.1.thread ], [ %5, %vaarg.end.1 ]
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area10.123, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  %14 = load i32, ptr %overflow_arg_area10.123, align 4, !tbaa !9
  br label %vaarg.end.3.thread

vaarg.end.2:                                      ; preds = %vaarg.end.1
  %15 = zext nneg i32 %10 to i64
  %16 = getelementptr i8, ptr %reg_save_area, i64 %15
  %17 = add nuw nsw i32 %ap.promoted, 24
  store i32 %17, ptr %ap, align 16
  %18 = load i32, ptr %16, align 4, !tbaa !9
  %fits_in_gp.3 = icmp ult i32 %ap.promoted, 17
  br i1 %fits_in_gp.3, label %vaarg.end.3, label %vaarg.end.3.thread

vaarg.end.3.thread:                               ; preds = %vaarg.end.2, %vaarg.end.2.thread
  %19 = phi i32 [ %14, %vaarg.end.2.thread ], [ %18, %vaarg.end.2 ]
  %overflow_arg_area10.229 = phi ptr [ %overflow_arg_area.next.2, %vaarg.end.2.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.2 ]
  %20 = phi i32 [ %13, %vaarg.end.2.thread ], [ %5, %vaarg.end.2 ]
  %21 = phi i32 [ %12, %vaarg.end.2.thread ], [ %11, %vaarg.end.2 ]
  %overflow_arg_area.next.3 = getelementptr i8, ptr %overflow_arg_area10.229, i64 8
  store ptr %overflow_arg_area.next.3, ptr %overflow_arg_area_p, align 8
  %22 = load i32, ptr %overflow_arg_area10.229, align 4, !tbaa !9
  br label %vaarg.in_mem.4

vaarg.end.3:                                      ; preds = %vaarg.end.2
  %23 = zext nneg i32 %17 to i64
  %24 = getelementptr i8, ptr %reg_save_area, i64 %23
  %25 = or disjoint i32 %ap.promoted, 32
  store i32 %25, ptr %ap, align 16
  %26 = load i32, ptr %24, align 4, !tbaa !9
  %fits_in_gp.4 = icmp samesign ult i32 %25, 41
  br i1 %fits_in_gp.4, label %vaarg.in_reg.4, label %vaarg.in_mem.4

vaarg.in_mem.4:                                   ; preds = %vaarg.end.3.thread, %vaarg.end.3
  %27 = phi i32 [ %22, %vaarg.end.3.thread ], [ %26, %vaarg.end.3 ]
  %overflow_arg_area10.335 = phi ptr [ %overflow_arg_area.next.3, %vaarg.end.3.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.3 ]
  %28 = phi i32 [ %21, %vaarg.end.3.thread ], [ %11, %vaarg.end.3 ]
  %29 = phi i32 [ %20, %vaarg.end.3.thread ], [ %5, %vaarg.end.3 ]
  %30 = phi i32 [ %19, %vaarg.end.3.thread ], [ %18, %vaarg.end.3 ]
  %overflow_arg_area.next.4 = getelementptr i8, ptr %overflow_arg_area10.335, i64 8
  store ptr %overflow_arg_area.next.4, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.4

vaarg.in_reg.4:                                   ; preds = %vaarg.end.3
  %31 = zext nneg i32 %25 to i64
  %32 = getelementptr i8, ptr %reg_save_area, i64 %31
  %33 = add nuw nsw i32 %ap.promoted, 40
  store i32 %33, ptr %ap, align 16
  br label %vaarg.end.4

vaarg.end.4:                                      ; preds = %vaarg.in_reg.4, %vaarg.in_mem.4
  %34 = phi i32 [ %26, %vaarg.in_reg.4 ], [ %27, %vaarg.in_mem.4 ]
  %35 = phi i32 [ %11, %vaarg.in_reg.4 ], [ %28, %vaarg.in_mem.4 ]
  %36 = phi i32 [ %5, %vaarg.in_reg.4 ], [ %29, %vaarg.in_mem.4 ]
  %37 = phi i32 [ %18, %vaarg.in_reg.4 ], [ %30, %vaarg.in_mem.4 ]
  %vaarg.addr.4 = phi ptr [ %32, %vaarg.in_reg.4 ], [ %overflow_arg_area10.335, %vaarg.in_mem.4 ]
  %conv = sext i32 %36 to i64
  %conv.1 = sext i32 %35 to i64
  %add.1 = add nsw i64 %conv, %conv.1
  %conv.2 = sext i32 %37 to i64
  %add.2 = add nsw i64 %add.1, %conv.2
  %conv.3 = sext i32 %34 to i64
  %add.3 = add nsw i64 %add.2, %conv.3
  %38 = load i32, ptr %vaarg.addr.4, align 4, !tbaa !9
  %conv.4 = sext i32 %38 to i64
  %add.4 = add nsw i64 %add.3, %conv.4
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #5
  ret i64 %add.4
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define internal double @avg(i32 %n, ...) unnamed_addr #2 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #5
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
  %1 = load double, ptr %overflow_arg_area_p.promoted, align 8, !tbaa !10
  br label %vaarg.end.1.thread

vaarg.end:                                        ; preds = %entry
  %2 = zext nneg i32 %fp_offset_p.promoted to i64
  %3 = getelementptr i8, ptr %reg_save_area, i64 %2
  %4 = add nuw nsw i32 %fp_offset_p.promoted, 16
  store i32 %4, ptr %fp_offset_p, align 4
  %5 = load double, ptr %3, align 8, !tbaa !10
  %fits_in_fp.1 = icmp ult i32 %fp_offset_p.promoted, 145
  br i1 %fits_in_fp.1, label %vaarg.end.1, label %vaarg.end.1.thread

vaarg.end.1.thread:                               ; preds = %vaarg.end, %vaarg.end.thread
  %6 = phi double [ %1, %vaarg.end.thread ], [ %5, %vaarg.end ]
  %overflow_arg_area1118 = phi ptr [ %overflow_arg_area.next, %vaarg.end.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end ]
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area1118, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  %7 = load double, ptr %overflow_arg_area1118, align 8, !tbaa !10
  br label %vaarg.in_mem.2

vaarg.end.1:                                      ; preds = %vaarg.end
  %8 = zext nneg i32 %4 to i64
  %9 = getelementptr i8, ptr %reg_save_area, i64 %8
  %10 = add nuw nsw i32 %fp_offset_p.promoted, 32
  store i32 %10, ptr %fp_offset_p, align 4
  %11 = load double, ptr %9, align 8, !tbaa !10
  %fits_in_fp.2 = icmp ult i32 %fp_offset_p.promoted, 129
  br i1 %fits_in_fp.2, label %vaarg.in_reg.2, label %vaarg.in_mem.2

vaarg.in_mem.2:                                   ; preds = %vaarg.end.1.thread, %vaarg.end.1
  %12 = phi double [ %7, %vaarg.end.1.thread ], [ %11, %vaarg.end.1 ]
  %overflow_arg_area11.124 = phi ptr [ %overflow_arg_area.next.1, %vaarg.end.1.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.1 ]
  %13 = phi double [ %6, %vaarg.end.1.thread ], [ %5, %vaarg.end.1 ]
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area11.124, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.2

vaarg.in_reg.2:                                   ; preds = %vaarg.end.1
  %14 = zext nneg i32 %10 to i64
  %15 = getelementptr i8, ptr %reg_save_area, i64 %14
  %16 = add nuw nsw i32 %fp_offset_p.promoted, 48
  store i32 %16, ptr %fp_offset_p, align 4
  br label %vaarg.end.2

vaarg.end.2:                                      ; preds = %vaarg.in_reg.2, %vaarg.in_mem.2
  %17 = phi double [ %11, %vaarg.in_reg.2 ], [ %12, %vaarg.in_mem.2 ]
  %18 = phi double [ %5, %vaarg.in_reg.2 ], [ %13, %vaarg.in_mem.2 ]
  %vaarg.addr.2 = phi ptr [ %15, %vaarg.in_reg.2 ], [ %overflow_arg_area11.124, %vaarg.in_mem.2 ]
  %add = fadd double %18, 0.000000e+00
  %add.1 = fadd double %add, %17
  %19 = load double, ptr %vaarg.addr.2, align 8, !tbaa !10
  %add.2 = fadd double %add.1, %19
  call void @llvm.va_end.p0(ptr nonnull %ap)
  %div = fdiv double %add.2, 3.000000e+00
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #5
  ret double %div
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #4

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #5 = { nounwind }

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
