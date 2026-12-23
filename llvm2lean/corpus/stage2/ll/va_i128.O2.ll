; ModuleID = 'src/va_i128.c'
source_filename = "src/va_i128.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i64 (i32, ...) @w(i32 poison, i128 noundef 55340232221128654852, i32 noundef 1, i128 noundef 55340232221128654852, i32 noundef 2, i128 noundef 55340232221128654852, i32 noundef 3)
  %conv = trunc i64 %call to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define internal i64 @w(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #4
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %ap.promoted = load i32, ptr %ap, align 16
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  %fits_in_gp = icmp ult i32 %ap.promoted, 33
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %entry
  %1 = zext nneg i32 %ap.promoted to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %tmp.0.copyload = load i128, ptr %2, align 8
  %3 = add nuw nsw i32 %ap.promoted, 16
  store i32 %3, ptr %ap, align 16
  %extract.t59 = trunc i128 %tmp.0.copyload to i64
  %extract62 = lshr i128 %tmp.0.copyload, 64
  %extract.t63 = trunc nuw i128 %extract62 to i64
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %entry
  %4 = getelementptr inbounds nuw i8, ptr %overflow_arg_area_p.promoted, i64 15
  %overflow_arg_area.aligned = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %4, i64 -16)
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area.aligned, i64 16
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem = load i128, ptr %overflow_arg_area.aligned, align 16, !tbaa !9
  %extract.t58 = trunc i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem to i64
  %extract60 = lshr i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem, 64
  %extract.t61 = trunc nuw i128 %extract60 to i64
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink56.off0 = phi i64 [ %extract.t58, %vaarg.in_mem ], [ %extract.t59, %vaarg.in_reg ]
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink56.off64 = phi i64 [ %extract.t61, %vaarg.in_mem ], [ %extract.t63, %vaarg.in_reg ]
  %overflow_arg_area34 = phi ptr [ %overflow_arg_area.next, %vaarg.in_mem ], [ %overflow_arg_area_p.promoted, %vaarg.in_reg ]
  %gp_offset6.pr28 = phi i32 [ %ap.promoted, %vaarg.in_mem ], [ %3, %vaarg.in_reg ]
  %fits_in_gp7 = icmp ult i32 %gp_offset6.pr28, 41
  br i1 %fits_in_gp7, label %vaarg.end14, label %vaarg.end14.thread

vaarg.end14.thread:                               ; preds = %vaarg.end
  %overflow_arg_area.next13 = getelementptr i8, ptr %overflow_arg_area34, i64 8
  store ptr %overflow_arg_area.next13, ptr %overflow_arg_area_p, align 8
  %5 = load i32, ptr %overflow_arg_area34, align 4, !tbaa !11
  br label %vaarg.in_mem.1

vaarg.end14:                                      ; preds = %vaarg.end
  %6 = zext nneg i32 %gp_offset6.pr28 to i64
  %7 = getelementptr i8, ptr %reg_save_area, i64 %6
  %8 = add nuw nsw i32 %gp_offset6.pr28, 8
  store i32 %8, ptr %ap, align 16
  %9 = load i32, ptr %7, align 4, !tbaa !11
  %fits_in_gp.1 = icmp ult i32 %gp_offset6.pr28, 25
  br i1 %fits_in_gp.1, label %vaarg.in_reg.1, label %vaarg.in_mem.1

vaarg.in_mem.1:                                   ; preds = %vaarg.end14.thread, %vaarg.end14
  %10 = phi i32 [ %5, %vaarg.end14.thread ], [ %9, %vaarg.end14 ]
  %gp_offset6.pr2743 = phi i32 [ %gp_offset6.pr28, %vaarg.end14.thread ], [ %8, %vaarg.end14 ]
  %overflow_arg_area3342 = phi ptr [ %overflow_arg_area.next13, %vaarg.end14.thread ], [ %overflow_arg_area34, %vaarg.end14 ]
  %11 = getelementptr inbounds nuw i8, ptr %overflow_arg_area3342, i64 15
  %overflow_arg_area.aligned.1 = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %11, i64 -16)
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area.aligned.1, i64 16
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.1 = load i128, ptr %overflow_arg_area.aligned.1, align 16, !tbaa !9
  %extract.t64 = trunc i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.1 to i64
  %extract66 = lshr i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.1, 64
  %extract.t67 = trunc nuw i128 %extract66 to i64
  br label %vaarg.end.1

vaarg.in_reg.1:                                   ; preds = %vaarg.end14
  %12 = zext nneg i32 %8 to i64
  %13 = getelementptr i8, ptr %reg_save_area, i64 %12
  %tmp.0.copyload.1 = load i128, ptr %13, align 8
  %14 = add nuw nsw i32 %gp_offset6.pr28, 24
  store i32 %14, ptr %ap, align 16
  %extract.t = trunc i128 %tmp.0.copyload.1 to i64
  %extract = lshr i128 %tmp.0.copyload.1, 64
  %extract.t65 = trunc nuw i128 %extract to i64
  br label %vaarg.end.1

vaarg.end.1:                                      ; preds = %vaarg.in_reg.1, %vaarg.in_mem.1
  %tmp.0.copyload.1.sink57.off0 = phi i64 [ %extract.t, %vaarg.in_reg.1 ], [ %extract.t64, %vaarg.in_mem.1 ]
  %tmp.0.copyload.1.sink57.off64 = phi i64 [ %extract.t65, %vaarg.in_reg.1 ], [ %extract.t67, %vaarg.in_mem.1 ]
  %15 = phi i32 [ %9, %vaarg.in_reg.1 ], [ %10, %vaarg.in_mem.1 ]
  %overflow_arg_area34.1 = phi ptr [ %overflow_arg_area34, %vaarg.in_reg.1 ], [ %overflow_arg_area.next.1, %vaarg.in_mem.1 ]
  %gp_offset6.pr28.1 = phi i32 [ %14, %vaarg.in_reg.1 ], [ %gp_offset6.pr2743, %vaarg.in_mem.1 ]
  %fits_in_gp7.1 = icmp ult i32 %gp_offset6.pr28.1, 41
  br i1 %fits_in_gp7.1, label %vaarg.in_reg8.1, label %vaarg.in_mem10.1

vaarg.in_mem10.1:                                 ; preds = %vaarg.end.1
  %overflow_arg_area.next13.1 = getelementptr i8, ptr %overflow_arg_area34.1, i64 8
  store ptr %overflow_arg_area.next13.1, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end14.2

vaarg.in_reg8.1:                                  ; preds = %vaarg.end.1
  %16 = zext nneg i32 %gp_offset6.pr28.1 to i64
  %17 = getelementptr i8, ptr %reg_save_area, i64 %16
  %18 = add nuw nsw i32 %gp_offset6.pr28.1, 8
  store i32 %18, ptr %ap, align 16
  br label %vaarg.end14.2

vaarg.end14.2:                                    ; preds = %vaarg.in_reg8.1, %vaarg.in_mem10.1
  %overflow_arg_area33.1 = phi ptr [ %overflow_arg_area34.1, %vaarg.in_reg8.1 ], [ %overflow_arg_area.next13.1, %vaarg.in_mem10.1 ]
  %vaarg.addr15.1 = phi ptr [ %17, %vaarg.in_reg8.1 ], [ %overflow_arg_area34.1, %vaarg.in_mem10.1 ]
  %19 = load i32, ptr %vaarg.addr15.1, align 4, !tbaa !11
  %20 = getelementptr inbounds nuw i8, ptr %overflow_arg_area33.1, i64 15
  %overflow_arg_area.aligned.2 = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %20, i64 -16)
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area.aligned.2, i64 16
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.2 = load i128, ptr %overflow_arg_area.aligned.2, align 16, !tbaa !9
  %overflow_arg_area.next13.2 = getelementptr i8, ptr %overflow_arg_area.aligned.2, i64 24
  store ptr %overflow_arg_area.next13.2, ptr %overflow_arg_area_p, align 8
  %extract25.2 = lshr i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.2, 64
  %extract.t26.2 = trunc nuw i128 %extract25.2 to i64
  %extract.t23.2 = trunc i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.2 to i64
  %add3 = add i64 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink56.off0, %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink56.off64
  %conv16 = sext i32 %15 to i64
  %add17 = add nsw i64 %add3, %conv16
  %add.1 = add i64 %tmp.0.copyload.1.sink57.off0, %add17
  %add3.1 = add i64 %add.1, %tmp.0.copyload.1.sink57.off64
  %conv16.1 = sext i32 %19 to i64
  %add17.1 = add nsw i64 %add3.1, %conv16.1
  %21 = load i32, ptr %overflow_arg_area.next.2, align 16, !tbaa !11
  %conv16.2 = sext i32 %21 to i64
  %add.2 = add i64 %add17.1, %extract.t23.2
  %add3.2 = add i64 %add.2, %extract.t26.2
  %add17.2 = add nsw i64 %add3.2, %conv16.2
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #4
  ret i64 %add17.2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #2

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
!9 = !{!10, !10, i64 0}
!10 = !{!"__int128", !7, i64 0}
!11 = !{!6, !6, i64 0}
