; ModuleID = 'src/va_sum.c'
source_filename = "src/va_sum.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: nofree norecurse nosync nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i32 (i32, ...) @sum(i32 noundef 7, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i32 noundef 6, i32 noundef 7)
  %call1 = tail call i32 (i32, ...) @sum(i32 noundef 0)
  %add = add nsw i32 %call1, %call
  %call2 = tail call i32 (i32, ...) @sum(i32 noundef 2, i32 noundef 10, i32 noundef 20)
  %add3 = add nsw i32 %add, %call2
  ret i32 %add3
}

; Function Attrs: nofree norecurse nosync nounwind uwtable
define internal i32 @sum(i32 noundef range(i32 0, 8) %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #3
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %cmp7.not = icmp eq i32 %n, 0
  br i1 %cmp7.not, label %for.cond.cleanup, label %for.body.lr.ph

for.body.lr.ph:                                   ; preds = %entry
  %ap.promoted = load i32, ptr %ap, align 16
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  %fits_in_gp = icmp ult i32 %ap.promoted, 41
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

for.cond.cleanup:                                 ; preds = %vaarg.end, %vaarg.end.1, %vaarg.end.2, %vaarg.end.3, %vaarg.end.4, %vaarg.end.5, %vaarg.end.6, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %4, %vaarg.end ], [ %add.1, %vaarg.end.1 ], [ %add.2, %vaarg.end.2 ], [ %add.3, %vaarg.end.3 ], [ %add.4, %vaarg.end.4 ], [ %add.5, %vaarg.end.5 ], [ %add.6, %vaarg.end.6 ]
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret i32 %s.0.lcssa

vaarg.in_reg:                                     ; preds = %for.body.lr.ph
  %1 = zext nneg i32 %ap.promoted to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %3 = add nuw nsw i32 %ap.promoted, 8
  store i32 %3, ptr %ap, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %for.body.lr.ph
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area_p.promoted, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %overflow_arg_area11 = phi ptr [ %overflow_arg_area_p.promoted, %vaarg.in_reg ], [ %overflow_arg_area.next, %vaarg.in_mem ]
  %gp_offset5 = phi i32 [ %3, %vaarg.in_reg ], [ %ap.promoted, %vaarg.in_mem ]
  %vaarg.addr = phi ptr [ %2, %vaarg.in_reg ], [ %overflow_arg_area_p.promoted, %vaarg.in_mem ]
  %4 = load i32, ptr %vaarg.addr, align 4, !tbaa !9
  %exitcond.not = icmp eq i32 %n, 1
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body.1

for.body.1:                                       ; preds = %vaarg.end
  %fits_in_gp.1 = icmp ult i32 %gp_offset5, 41
  br i1 %fits_in_gp.1, label %vaarg.in_reg.1, label %vaarg.in_mem.1

vaarg.in_mem.1:                                   ; preds = %for.body.1
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area11, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.1

vaarg.in_reg.1:                                   ; preds = %for.body.1
  %5 = zext nneg i32 %gp_offset5 to i64
  %6 = getelementptr i8, ptr %reg_save_area, i64 %5
  %7 = add nuw nsw i32 %gp_offset5, 8
  store i32 %7, ptr %ap, align 16
  br label %vaarg.end.1

vaarg.end.1:                                      ; preds = %vaarg.in_reg.1, %vaarg.in_mem.1
  %overflow_arg_area11.1 = phi ptr [ %overflow_arg_area11, %vaarg.in_reg.1 ], [ %overflow_arg_area.next.1, %vaarg.in_mem.1 ]
  %gp_offset5.1 = phi i32 [ %7, %vaarg.in_reg.1 ], [ %gp_offset5, %vaarg.in_mem.1 ]
  %vaarg.addr.1 = phi ptr [ %6, %vaarg.in_reg.1 ], [ %overflow_arg_area11, %vaarg.in_mem.1 ]
  %8 = load i32, ptr %vaarg.addr.1, align 4, !tbaa !9
  %add.1 = add nsw i32 %8, %4
  %exitcond.not.1 = icmp eq i32 %n, 2
  br i1 %exitcond.not.1, label %for.cond.cleanup, label %for.body.2

for.body.2:                                       ; preds = %vaarg.end.1
  %fits_in_gp.2 = icmp ult i32 %gp_offset5.1, 41
  br i1 %fits_in_gp.2, label %vaarg.in_reg.2, label %vaarg.in_mem.2

vaarg.in_mem.2:                                   ; preds = %for.body.2
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area11.1, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.2

vaarg.in_reg.2:                                   ; preds = %for.body.2
  %9 = zext nneg i32 %gp_offset5.1 to i64
  %10 = getelementptr i8, ptr %reg_save_area, i64 %9
  %11 = add nuw nsw i32 %gp_offset5.1, 8
  store i32 %11, ptr %ap, align 16
  br label %vaarg.end.2

vaarg.end.2:                                      ; preds = %vaarg.in_reg.2, %vaarg.in_mem.2
  %overflow_arg_area11.2 = phi ptr [ %overflow_arg_area11.1, %vaarg.in_reg.2 ], [ %overflow_arg_area.next.2, %vaarg.in_mem.2 ]
  %gp_offset5.2 = phi i32 [ %11, %vaarg.in_reg.2 ], [ %gp_offset5.1, %vaarg.in_mem.2 ]
  %vaarg.addr.2 = phi ptr [ %10, %vaarg.in_reg.2 ], [ %overflow_arg_area11.1, %vaarg.in_mem.2 ]
  %12 = load i32, ptr %vaarg.addr.2, align 4, !tbaa !9
  %add.2 = add nsw i32 %12, %add.1
  %exitcond.not.2 = icmp eq i32 %n, 3
  br i1 %exitcond.not.2, label %for.cond.cleanup, label %for.body.3

for.body.3:                                       ; preds = %vaarg.end.2
  %fits_in_gp.3 = icmp ult i32 %gp_offset5.2, 41
  br i1 %fits_in_gp.3, label %vaarg.in_reg.3, label %vaarg.in_mem.3

vaarg.in_mem.3:                                   ; preds = %for.body.3
  %overflow_arg_area.next.3 = getelementptr i8, ptr %overflow_arg_area11.2, i64 8
  store ptr %overflow_arg_area.next.3, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.3

vaarg.in_reg.3:                                   ; preds = %for.body.3
  %13 = zext nneg i32 %gp_offset5.2 to i64
  %14 = getelementptr i8, ptr %reg_save_area, i64 %13
  %15 = add nuw nsw i32 %gp_offset5.2, 8
  store i32 %15, ptr %ap, align 16
  br label %vaarg.end.3

vaarg.end.3:                                      ; preds = %vaarg.in_reg.3, %vaarg.in_mem.3
  %overflow_arg_area11.3 = phi ptr [ %overflow_arg_area11.2, %vaarg.in_reg.3 ], [ %overflow_arg_area.next.3, %vaarg.in_mem.3 ]
  %gp_offset5.3 = phi i32 [ %15, %vaarg.in_reg.3 ], [ %gp_offset5.2, %vaarg.in_mem.3 ]
  %vaarg.addr.3 = phi ptr [ %14, %vaarg.in_reg.3 ], [ %overflow_arg_area11.2, %vaarg.in_mem.3 ]
  %16 = load i32, ptr %vaarg.addr.3, align 4, !tbaa !9
  %add.3 = add nsw i32 %16, %add.2
  %exitcond.not.3 = icmp eq i32 %n, 4
  br i1 %exitcond.not.3, label %for.cond.cleanup, label %for.body.4

for.body.4:                                       ; preds = %vaarg.end.3
  %fits_in_gp.4 = icmp ult i32 %gp_offset5.3, 41
  br i1 %fits_in_gp.4, label %vaarg.in_reg.4, label %vaarg.in_mem.4

vaarg.in_mem.4:                                   ; preds = %for.body.4
  %overflow_arg_area.next.4 = getelementptr i8, ptr %overflow_arg_area11.3, i64 8
  store ptr %overflow_arg_area.next.4, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.4

vaarg.in_reg.4:                                   ; preds = %for.body.4
  %17 = zext nneg i32 %gp_offset5.3 to i64
  %18 = getelementptr i8, ptr %reg_save_area, i64 %17
  %19 = add nuw nsw i32 %gp_offset5.3, 8
  store i32 %19, ptr %ap, align 16
  br label %vaarg.end.4

vaarg.end.4:                                      ; preds = %vaarg.in_reg.4, %vaarg.in_mem.4
  %overflow_arg_area11.4 = phi ptr [ %overflow_arg_area11.3, %vaarg.in_reg.4 ], [ %overflow_arg_area.next.4, %vaarg.in_mem.4 ]
  %gp_offset5.4 = phi i32 [ %19, %vaarg.in_reg.4 ], [ %gp_offset5.3, %vaarg.in_mem.4 ]
  %vaarg.addr.4 = phi ptr [ %18, %vaarg.in_reg.4 ], [ %overflow_arg_area11.3, %vaarg.in_mem.4 ]
  %20 = load i32, ptr %vaarg.addr.4, align 4, !tbaa !9
  %add.4 = add nsw i32 %20, %add.3
  %exitcond.not.4 = icmp eq i32 %n, 5
  br i1 %exitcond.not.4, label %for.cond.cleanup, label %for.body.5

for.body.5:                                       ; preds = %vaarg.end.4
  %fits_in_gp.5 = icmp ult i32 %gp_offset5.4, 41
  br i1 %fits_in_gp.5, label %vaarg.in_reg.5, label %vaarg.in_mem.5

vaarg.in_mem.5:                                   ; preds = %for.body.5
  %overflow_arg_area.next.5 = getelementptr i8, ptr %overflow_arg_area11.4, i64 8
  store ptr %overflow_arg_area.next.5, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.5

vaarg.in_reg.5:                                   ; preds = %for.body.5
  %21 = zext nneg i32 %gp_offset5.4 to i64
  %22 = getelementptr i8, ptr %reg_save_area, i64 %21
  %23 = add nuw nsw i32 %gp_offset5.4, 8
  store i32 %23, ptr %ap, align 16
  br label %vaarg.end.5

vaarg.end.5:                                      ; preds = %vaarg.in_reg.5, %vaarg.in_mem.5
  %overflow_arg_area11.5 = phi ptr [ %overflow_arg_area11.4, %vaarg.in_reg.5 ], [ %overflow_arg_area.next.5, %vaarg.in_mem.5 ]
  %gp_offset5.5 = phi i32 [ %23, %vaarg.in_reg.5 ], [ %gp_offset5.4, %vaarg.in_mem.5 ]
  %vaarg.addr.5 = phi ptr [ %22, %vaarg.in_reg.5 ], [ %overflow_arg_area11.4, %vaarg.in_mem.5 ]
  %24 = load i32, ptr %vaarg.addr.5, align 4, !tbaa !9
  %add.5 = add nsw i32 %24, %add.4
  %exitcond.not.5 = icmp eq i32 %n, 6
  br i1 %exitcond.not.5, label %for.cond.cleanup, label %for.body.6

for.body.6:                                       ; preds = %vaarg.end.5
  %fits_in_gp.6 = icmp ult i32 %gp_offset5.5, 41
  br i1 %fits_in_gp.6, label %vaarg.in_reg.6, label %vaarg.in_mem.6

vaarg.in_mem.6:                                   ; preds = %for.body.6
  %overflow_arg_area.next.6 = getelementptr i8, ptr %overflow_arg_area11.5, i64 8
  store ptr %overflow_arg_area.next.6, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.6

vaarg.in_reg.6:                                   ; preds = %for.body.6
  %25 = zext nneg i32 %gp_offset5.5 to i64
  %26 = getelementptr i8, ptr %reg_save_area, i64 %25
  %27 = add nuw nsw i32 %gp_offset5.5, 8
  store i32 %27, ptr %ap, align 16
  br label %vaarg.end.6

vaarg.end.6:                                      ; preds = %vaarg.in_reg.6, %vaarg.in_mem.6
  %vaarg.addr.6 = phi ptr [ %26, %vaarg.in_reg.6 ], [ %overflow_arg_area11.5, %vaarg.in_mem.6 ]
  %28 = load i32, ptr %vaarg.addr.6, align 4, !tbaa !9
  %add.6 = add nsw i32 %28, %add.5
  br label %for.cond.cleanup
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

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
