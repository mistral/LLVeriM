; ModuleID = 'src/va_copy.c'
source_filename = "src/va_copy.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: nofree norecurse nosync nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i32 (i32, ...) @twice(i32 poison, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i32 noundef 6, i32 noundef 7, i32 noundef 8)
  ret i32 %call
}

; Function Attrs: nofree norecurse nosync nounwind uwtable
define internal i32 @twice(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  %aq = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #3
  call void @llvm.lifetime.start.p0(ptr nonnull %aq) #3
  call void @llvm.va_start.p0(ptr nonnull %ap)
  call void @llvm.va_copy.p0(ptr nonnull %aq, ptr nonnull %ap)
  %ap.promoted = load i32, ptr %ap, align 16
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  br label %for.body

for.cond5.preheader:                              ; preds = %vaarg.end
  %aq.promoted = load i32, ptr %aq, align 16
  %overflow_arg_area_p16 = getelementptr inbounds nuw i8, ptr %aq, i64 8
  %1 = getelementptr inbounds nuw i8, ptr %aq, i64 16
  %reg_save_area14 = load ptr, ptr %1, align 16
  %overflow_arg_area_p16.promoted = load ptr, ptr %overflow_arg_area_p16, align 8
  br label %for.body8

for.body:                                         ; preds = %entry, %vaarg.end
  %overflow_arg_area44 = phi ptr [ %overflow_arg_area_p.promoted, %entry ], [ %overflow_arg_area43, %vaarg.end ]
  %i.042 = phi i32 [ 0, %entry ], [ %inc, %vaarg.end ]
  %s.041 = phi i32 [ 0, %entry ], [ %add, %vaarg.end ]
  %gp_offset3940 = phi i32 [ %ap.promoted, %entry ], [ %gp_offset38, %vaarg.end ]
  %fits_in_gp = icmp ult i32 %gp_offset3940, 41
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %for.body
  %2 = zext nneg i32 %gp_offset3940 to i64
  %3 = getelementptr i8, ptr %reg_save_area, i64 %2
  %4 = add nuw nsw i32 %gp_offset3940, 8
  store i32 %4, ptr %ap, align 16
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %for.body
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area44, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %overflow_arg_area43 = phi ptr [ %overflow_arg_area44, %vaarg.in_reg ], [ %overflow_arg_area.next, %vaarg.in_mem ]
  %gp_offset38 = phi i32 [ %4, %vaarg.in_reg ], [ %gp_offset3940, %vaarg.in_mem ]
  %vaarg.addr = phi ptr [ %3, %vaarg.in_reg ], [ %overflow_arg_area44, %vaarg.in_mem ]
  %5 = load i32, ptr %vaarg.addr, align 4, !tbaa !9
  %add = add nsw i32 %5, %s.041
  %inc = add nuw nsw i32 %i.042, 1
  %exitcond.not = icmp eq i32 %inc, 8
  br i1 %exitcond.not, label %for.cond5.preheader, label %for.body, !llvm.loop !10

for.cond.cleanup7:                                ; preds = %vaarg.end19
  call void @llvm.va_end.p0(ptr %aq)
  call void @llvm.va_end.p0(ptr %ap)
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %ap.promoted.i = load i32, ptr %ap, align 16
  %overflow_arg_area_p.i = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %6 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %overflow_arg_area_p.i.promoted = load ptr, ptr %overflow_arg_area_p.i, align 8
  %reg_save_area.i = load ptr, ptr %6, align 16
  br label %for.body.i

for.body.i:                                       ; preds = %vaarg.end.i, %for.cond.cleanup7
  %overflow_arg_area.next.i53 = phi ptr [ %overflow_arg_area_p.i.promoted, %for.cond.cleanup7 ], [ %overflow_arg_area.next.i52, %vaarg.end.i ]
  %i.07.i = phi i32 [ 0, %for.cond.cleanup7 ], [ %inc.i, %vaarg.end.i ]
  %s.06.i = phi i32 [ 0, %for.cond.cleanup7 ], [ %add.i, %vaarg.end.i ]
  %gp_offset45.i = phi i32 [ %ap.promoted.i, %for.cond.cleanup7 ], [ %gp_offset3.i, %vaarg.end.i ]
  %fits_in_gp.i = icmp ult i32 %gp_offset45.i, 41
  br i1 %fits_in_gp.i, label %vaarg.in_reg.i, label %vaarg.in_mem.i

vaarg.in_reg.i:                                   ; preds = %for.body.i
  %7 = zext nneg i32 %gp_offset45.i to i64
  %8 = getelementptr i8, ptr %reg_save_area.i, i64 %7
  %9 = add nuw nsw i32 %gp_offset45.i, 8
  store i32 %9, ptr %ap, align 16
  br label %vaarg.end.i

vaarg.in_mem.i:                                   ; preds = %for.body.i
  %overflow_arg_area.next.i = getelementptr i8, ptr %overflow_arg_area.next.i53, i64 8
  store ptr %overflow_arg_area.next.i, ptr %overflow_arg_area_p.i, align 8
  br label %vaarg.end.i

vaarg.end.i:                                      ; preds = %vaarg.in_mem.i, %vaarg.in_reg.i
  %overflow_arg_area.next.i52 = phi ptr [ %overflow_arg_area.next.i53, %vaarg.in_reg.i ], [ %overflow_arg_area.next.i, %vaarg.in_mem.i ]
  %gp_offset3.i = phi i32 [ %9, %vaarg.in_reg.i ], [ %gp_offset45.i, %vaarg.in_mem.i ]
  %vaarg.addr.i = phi ptr [ %8, %vaarg.in_reg.i ], [ %overflow_arg_area.next.i53, %vaarg.in_mem.i ]
  %10 = load i32, ptr %vaarg.addr.i, align 4, !tbaa !9
  %add.i = add nsw i32 %10, %s.06.i
  %inc.i = add nuw nsw i32 %i.07.i, 1
  %exitcond.not.i = icmp eq i32 %inc.i, 8
  br i1 %exitcond.not.i, label %vsum.exit, label %for.body.i, !llvm.loop !13

vsum.exit:                                        ; preds = %vaarg.end.i
  %add29 = add nsw i32 %add.i, %add21
  call void @llvm.va_end.p0(ptr %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %aq) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret i32 %add29

for.body8:                                        ; preds = %for.cond5.preheader, %vaarg.end19
  %overflow_arg_area1751 = phi ptr [ %overflow_arg_area_p16.promoted, %for.cond5.preheader ], [ %overflow_arg_area1750, %vaarg.end19 ]
  %i4.049 = phi i32 [ 0, %for.cond5.preheader ], [ %inc23, %vaarg.end19 ]
  %s.148 = phi i32 [ %add, %for.cond5.preheader ], [ %add21, %vaarg.end19 ]
  %gp_offset114647 = phi i32 [ %aq.promoted, %for.cond5.preheader ], [ %gp_offset1145, %vaarg.end19 ]
  %fits_in_gp12 = icmp ult i32 %gp_offset114647, 41
  br i1 %fits_in_gp12, label %vaarg.in_reg13, label %vaarg.in_mem15

vaarg.in_reg13:                                   ; preds = %for.body8
  %11 = zext nneg i32 %gp_offset114647 to i64
  %12 = getelementptr i8, ptr %reg_save_area14, i64 %11
  %13 = add nuw nsw i32 %gp_offset114647, 8
  store i32 %13, ptr %aq, align 16
  br label %vaarg.end19

vaarg.in_mem15:                                   ; preds = %for.body8
  %overflow_arg_area.next18 = getelementptr i8, ptr %overflow_arg_area1751, i64 8
  store ptr %overflow_arg_area.next18, ptr %overflow_arg_area_p16, align 8
  br label %vaarg.end19

vaarg.end19:                                      ; preds = %vaarg.in_mem15, %vaarg.in_reg13
  %overflow_arg_area1750 = phi ptr [ %overflow_arg_area1751, %vaarg.in_reg13 ], [ %overflow_arg_area.next18, %vaarg.in_mem15 ]
  %gp_offset1145 = phi i32 [ %13, %vaarg.in_reg13 ], [ %gp_offset114647, %vaarg.in_mem15 ]
  %vaarg.addr20 = phi ptr [ %12, %vaarg.in_reg13 ], [ %overflow_arg_area1751, %vaarg.in_mem15 ]
  %14 = load i32, ptr %vaarg.addr20, align 4, !tbaa !9
  %add21 = add nsw i32 %14, %s.148
  %inc23 = add nuw nsw i32 %i4.049, 1
  %exitcond54.not = icmp eq i32 %inc23, 8
  br i1 %exitcond54.not, label %for.cond.cleanup7, label %for.body8, !llvm.loop !14
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_copy.p0(ptr, ptr) #2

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
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !11, !12}
!14 = distinct !{!14, !11, !12}
