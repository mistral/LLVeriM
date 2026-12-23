; ModuleID = 'src/va_i128.c'
source_filename = "src/va_i128.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: nofree norecurse nosync nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i64 (i32, ...) @w(i32 poison, i128 noundef 55340232221128654852, i32 noundef 1, i128 noundef 55340232221128654852, i32 noundef 2, i128 noundef 55340232221128654852, i32 noundef 3)
  %conv = trunc i64 %call to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nofree norecurse nosync nounwind uwtable
define internal i64 @w(i32 %n, ...) unnamed_addr #0 {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ap) #4
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %ap.promoted = load i32, ptr %ap, align 16
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %0 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %0, align 16
  %overflow_arg_area_p11 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area_p.promoted = load ptr, ptr %overflow_arg_area_p, align 8
  br label %for.body

for.cond.cleanup:                                 ; preds = %vaarg.end14
  call void @llvm.va_end.p0(ptr %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #4
  ret i64 %add17

for.body:                                         ; preds = %entry, %vaarg.end14
  %overflow_arg_area35 = phi ptr [ %overflow_arg_area_p.promoted, %entry ], [ %overflow_arg_area33, %vaarg.end14 ]
  %s.032 = phi i64 [ 0, %entry ], [ %add17, %vaarg.end14 ]
  %i.031 = phi i32 [ 0, %entry ], [ %inc, %vaarg.end14 ]
  %gp_offset62730 = phi i32 [ %ap.promoted, %entry ], [ %gp_offset628, %vaarg.end14 ]
  %fits_in_gp = icmp ult i32 %gp_offset62730, 33
  br i1 %fits_in_gp, label %vaarg.in_reg, label %vaarg.in_mem

vaarg.in_reg:                                     ; preds = %for.body
  %1 = zext nneg i32 %gp_offset62730 to i64
  %2 = getelementptr i8, ptr %reg_save_area, i64 %1
  %tmp.0.copyload = load i128, ptr %2, align 8
  %3 = add nuw nsw i32 %gp_offset62730, 16
  store i32 %3, ptr %ap, align 16
  %extract.t37 = trunc i128 %tmp.0.copyload to i64
  %extract39 = lshr i128 %tmp.0.copyload, 64
  %extract.t40 = trunc nuw i128 %extract39 to i64
  br label %vaarg.end

vaarg.in_mem:                                     ; preds = %for.body
  %4 = getelementptr inbounds nuw i8, ptr %overflow_arg_area35, i64 15
  %overflow_arg_area.aligned = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %4, i64 -16)
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area.aligned, i64 16
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem = load i128, ptr %overflow_arg_area.aligned, align 16, !tbaa !9
  %extract.t = trunc i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem to i64
  %extract = lshr i128 %vaarg.addr.sroa.speculate.load.vaarg.in_mem, 64
  %extract.t38 = trunc nuw i128 %extract to i64
  br label %vaarg.end

vaarg.end:                                        ; preds = %vaarg.in_mem, %vaarg.in_reg
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink36.off0 = phi i64 [ %extract.t, %vaarg.in_mem ], [ %extract.t37, %vaarg.in_reg ]
  %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink36.off64 = phi i64 [ %extract.t38, %vaarg.in_mem ], [ %extract.t40, %vaarg.in_reg ]
  %overflow_arg_area34 = phi ptr [ %overflow_arg_area.next, %vaarg.in_mem ], [ %overflow_arg_area35, %vaarg.in_reg ]
  %gp_offset629 = phi i32 [ %gp_offset62730, %vaarg.in_mem ], [ %3, %vaarg.in_reg ]
  %fits_in_gp7 = icmp ult i32 %gp_offset629, 41
  br i1 %fits_in_gp7, label %vaarg.in_reg8, label %vaarg.in_mem10

vaarg.in_reg8:                                    ; preds = %vaarg.end
  %5 = zext nneg i32 %gp_offset629 to i64
  %6 = getelementptr i8, ptr %reg_save_area, i64 %5
  %7 = add nuw nsw i32 %gp_offset629, 8
  store i32 %7, ptr %ap, align 16
  br label %vaarg.end14

vaarg.in_mem10:                                   ; preds = %vaarg.end
  %overflow_arg_area.next13 = getelementptr i8, ptr %overflow_arg_area34, i64 8
  store ptr %overflow_arg_area.next13, ptr %overflow_arg_area_p11, align 8
  br label %vaarg.end14

vaarg.end14:                                      ; preds = %vaarg.in_mem10, %vaarg.in_reg8
  %overflow_arg_area33 = phi ptr [ %overflow_arg_area34, %vaarg.in_reg8 ], [ %overflow_arg_area.next13, %vaarg.in_mem10 ]
  %gp_offset628 = phi i32 [ %7, %vaarg.in_reg8 ], [ %gp_offset629, %vaarg.in_mem10 ]
  %vaarg.addr15 = phi ptr [ %6, %vaarg.in_reg8 ], [ %overflow_arg_area34, %vaarg.in_mem10 ]
  %8 = load i32, ptr %vaarg.addr15, align 4, !tbaa !11
  %conv16 = sext i32 %8 to i64
  %add = add i64 %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink36.off0, %s.032
  %add3 = add i64 %add, %vaarg.addr.sroa.speculate.load.vaarg.in_mem.sink36.off64
  %add17 = add nsw i64 %add3, %conv16
  %inc = add nuw nsw i32 %i.031, 1
  %exitcond.not = icmp eq i32 %inc, 3
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !12
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #2

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #2

attributes #0 = { nofree norecurse nosync nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!12 = distinct !{!12, !13, !14}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{!"llvm.loop.unroll.disable"}
