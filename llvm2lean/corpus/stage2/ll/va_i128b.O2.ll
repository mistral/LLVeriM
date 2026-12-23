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
  br i1 %fits_in_gp, label %vaarg.end, label %vaarg.end.thread

vaarg.end.thread:                                 ; preds = %entry
  %overflow_arg_area_p = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area = load ptr, ptr %overflow_arg_area_p, align 8
  %overflow_arg_area.next = getelementptr i8, ptr %overflow_arg_area, i64 8
  store ptr %overflow_arg_area.next, ptr %overflow_arg_area_p, align 8
  %0 = load i32, ptr %overflow_arg_area, align 4, !tbaa !9
  br label %vaarg.end12.thread

vaarg.end:                                        ; preds = %entry
  %1 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area = load ptr, ptr %1, align 16
  %2 = zext nneg i32 %gp_offset to i64
  %3 = getelementptr i8, ptr %reg_save_area, i64 %2
  %4 = add nuw nsw i32 %gp_offset, 8
  store i32 %4, ptr %ap, align 16
  %5 = load i32, ptr %3, align 4, !tbaa !9
  %fits_in_gp5 = icmp ult i32 %gp_offset, 33
  br i1 %fits_in_gp5, label %vaarg.end12, label %vaarg.end12.thread

vaarg.end12.thread:                               ; preds = %vaarg.end, %vaarg.end.thread
  %6 = phi i32 [ %0, %vaarg.end.thread ], [ %5, %vaarg.end ]
  %gp_offset17.pr82 = phi i32 [ %gp_offset, %vaarg.end.thread ], [ %4, %vaarg.end ]
  %overflow_arg_area_p9 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area10 = load ptr, ptr %overflow_arg_area_p9, align 8
  %overflow_arg_area.next11 = getelementptr i8, ptr %overflow_arg_area10, i64 8
  store ptr %overflow_arg_area.next11, ptr %overflow_arg_area_p9, align 8
  %7 = load i32, ptr %overflow_arg_area10, align 4, !tbaa !9
  br label %vaarg.end25.thread

vaarg.end12:                                      ; preds = %vaarg.end
  %8 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area7 = load ptr, ptr %8, align 16
  %9 = zext nneg i32 %4 to i64
  %10 = getelementptr i8, ptr %reg_save_area7, i64 %9
  %11 = add nuw nsw i32 %gp_offset, 16
  store i32 %11, ptr %ap, align 16
  %12 = load i32, ptr %10, align 4, !tbaa !9
  %fits_in_gp18 = icmp ult i32 %gp_offset, 25
  br i1 %fits_in_gp18, label %vaarg.end25, label %vaarg.end25.thread

vaarg.end25.thread:                               ; preds = %vaarg.end12, %vaarg.end12.thread
  %13 = phi i32 [ %7, %vaarg.end12.thread ], [ %12, %vaarg.end12 ]
  %gp_offset30.pr86 = phi i32 [ %gp_offset17.pr82, %vaarg.end12.thread ], [ %11, %vaarg.end12 ]
  %14 = phi i32 [ %6, %vaarg.end12.thread ], [ %5, %vaarg.end12 ]
  %overflow_arg_area_p22 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area23 = load ptr, ptr %overflow_arg_area_p22, align 8
  %overflow_arg_area.next24 = getelementptr i8, ptr %overflow_arg_area23, i64 8
  store ptr %overflow_arg_area.next24, ptr %overflow_arg_area_p22, align 8
  %15 = load i32, ptr %overflow_arg_area23, align 4, !tbaa !9
  br label %vaarg.end38.thread

vaarg.end25:                                      ; preds = %vaarg.end12
  %16 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area20 = load ptr, ptr %16, align 16
  %17 = zext nneg i32 %11 to i64
  %18 = getelementptr i8, ptr %reg_save_area20, i64 %17
  %19 = add nuw nsw i32 %gp_offset, 24
  store i32 %19, ptr %ap, align 16
  %20 = load i32, ptr %18, align 4, !tbaa !9
  %fits_in_gp31 = icmp ult i32 %gp_offset, 17
  br i1 %fits_in_gp31, label %vaarg.end38, label %vaarg.end38.thread

vaarg.end38.thread:                               ; preds = %vaarg.end25, %vaarg.end25.thread
  %21 = phi i32 [ %15, %vaarg.end25.thread ], [ %20, %vaarg.end25 ]
  %gp_offset43.pr90 = phi i32 [ %gp_offset30.pr86, %vaarg.end25.thread ], [ %19, %vaarg.end25 ]
  %22 = phi i32 [ %14, %vaarg.end25.thread ], [ %5, %vaarg.end25 ]
  %23 = phi i32 [ %13, %vaarg.end25.thread ], [ %12, %vaarg.end25 ]
  %overflow_arg_area_p35 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area36 = load ptr, ptr %overflow_arg_area_p35, align 8
  %overflow_arg_area.next37 = getelementptr i8, ptr %overflow_arg_area36, i64 8
  store ptr %overflow_arg_area.next37, ptr %overflow_arg_area_p35, align 8
  %24 = load i32, ptr %overflow_arg_area36, align 4, !tbaa !9
  br label %vaarg.end51

vaarg.end38:                                      ; preds = %vaarg.end25
  %25 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area33 = load ptr, ptr %25, align 16
  %26 = zext nneg i32 %19 to i64
  %27 = getelementptr i8, ptr %reg_save_area33, i64 %26
  %28 = or disjoint i32 %gp_offset, 32
  store i32 %28, ptr %ap, align 16
  %29 = load i32, ptr %27, align 4, !tbaa !9
  %fits_in_gp44 = icmp eq i32 %gp_offset, 0
  br i1 %fits_in_gp44, label %vaarg.end51.thread, label %vaarg.end51

vaarg.end51.thread:                               ; preds = %vaarg.end38
  %30 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area46 = load ptr, ptr %30, align 16
  %31 = getelementptr i8, ptr %reg_save_area46, i64 32
  %tmp.0.copyload = load i128, ptr %31, align 8
  store i32 48, ptr %ap, align 16
  %extract.t = trunc i128 %tmp.0.copyload to i64
  %extract = lshr i128 %tmp.0.copyload, 64
  %extract.t76 = trunc nuw i128 %extract to i64
  br label %vaarg.in_mem59

vaarg.end51:                                      ; preds = %vaarg.end38, %vaarg.end38.thread
  %32 = phi i32 [ %24, %vaarg.end38.thread ], [ %29, %vaarg.end38 ]
  %gp_offset55.pr94 = phi i32 [ %gp_offset43.pr90, %vaarg.end38.thread ], [ %28, %vaarg.end38 ]
  %33 = phi i32 [ %23, %vaarg.end38.thread ], [ %12, %vaarg.end38 ]
  %34 = phi i32 [ %22, %vaarg.end38.thread ], [ %5, %vaarg.end38 ]
  %35 = phi i32 [ %21, %vaarg.end38.thread ], [ %20, %vaarg.end38 ]
  %overflow_arg_area_p48 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area49 = load ptr, ptr %overflow_arg_area_p48, align 8
  %36 = getelementptr inbounds nuw i8, ptr %overflow_arg_area49, i64 15
  %overflow_arg_area49.aligned = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %36, i64 -16)
  %overflow_arg_area.next50 = getelementptr i8, ptr %overflow_arg_area49.aligned, i64 16
  store ptr %overflow_arg_area.next50, ptr %overflow_arg_area_p48, align 8
  %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47 = load i128, ptr %overflow_arg_area49.aligned, align 16, !tbaa !10
  %extract.t75 = trunc i128 %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47 to i64
  %extract77 = lshr i128 %vaarg.addr52.sroa.speculate.load.vaarg.in_mem47, 64
  %extract.t78 = trunc nuw i128 %extract77 to i64
  %fits_in_gp56 = icmp ult i32 %gp_offset55.pr94, 41
  br i1 %fits_in_gp56, label %vaarg.in_reg57, label %vaarg.in_mem59

vaarg.in_reg57:                                   ; preds = %vaarg.end51
  %37 = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %reg_save_area58 = load ptr, ptr %37, align 16
  %38 = zext nneg i32 %gp_offset55.pr94 to i64
  %39 = getelementptr i8, ptr %reg_save_area58, i64 %38
  %40 = add nuw nsw i32 %gp_offset55.pr94, 8
  store i32 %40, ptr %ap, align 16
  br label %vaarg.end63

vaarg.in_mem59:                                   ; preds = %vaarg.end51.thread, %vaarg.end51
  %vaarg.addr52.sroa.speculated.off64102 = phi i64 [ %extract.t76, %vaarg.end51.thread ], [ %extract.t78, %vaarg.end51 ]
  %vaarg.addr52.sroa.speculated.off0100 = phi i64 [ %extract.t, %vaarg.end51.thread ], [ %extract.t75, %vaarg.end51 ]
  %41 = phi i32 [ %20, %vaarg.end51.thread ], [ %35, %vaarg.end51 ]
  %42 = phi i32 [ %5, %vaarg.end51.thread ], [ %34, %vaarg.end51 ]
  %43 = phi i32 [ %12, %vaarg.end51.thread ], [ %33, %vaarg.end51 ]
  %44 = phi i32 [ %29, %vaarg.end51.thread ], [ %32, %vaarg.end51 ]
  %overflow_arg_area_p60 = getelementptr inbounds nuw i8, ptr %ap, i64 8
  %overflow_arg_area61 = load ptr, ptr %overflow_arg_area_p60, align 8
  %overflow_arg_area.next62 = getelementptr i8, ptr %overflow_arg_area61, i64 8
  store ptr %overflow_arg_area.next62, ptr %overflow_arg_area_p60, align 8
  br label %vaarg.end63

vaarg.end63:                                      ; preds = %vaarg.in_mem59, %vaarg.in_reg57
  %vaarg.addr52.sroa.speculated.off64101 = phi i64 [ %extract.t78, %vaarg.in_reg57 ], [ %vaarg.addr52.sroa.speculated.off64102, %vaarg.in_mem59 ]
  %vaarg.addr52.sroa.speculated.off099 = phi i64 [ %extract.t75, %vaarg.in_reg57 ], [ %vaarg.addr52.sroa.speculated.off0100, %vaarg.in_mem59 ]
  %45 = phi i32 [ %35, %vaarg.in_reg57 ], [ %41, %vaarg.in_mem59 ]
  %46 = phi i32 [ %34, %vaarg.in_reg57 ], [ %42, %vaarg.in_mem59 ]
  %47 = phi i32 [ %33, %vaarg.in_reg57 ], [ %43, %vaarg.in_mem59 ]
  %48 = phi i32 [ %32, %vaarg.in_reg57 ], [ %44, %vaarg.in_mem59 ]
  %vaarg.addr64 = phi ptr [ %39, %vaarg.in_reg57 ], [ %overflow_arg_area61, %vaarg.in_mem59 ]
  %conv40 = sext i32 %48 to i64
  %conv27 = sext i32 %45 to i64
  %conv14 = sext i32 %47 to i64
  %conv = sext i32 %46 to i64
  %49 = load i32, ptr %vaarg.addr64, align 4, !tbaa !9
  %conv65 = sext i32 %49 to i64
  call void @llvm.va_end.p0(ptr nonnull %ap)
  %add = add nsw i64 %conv14, %conv
  %add67 = add nsw i64 %add, %conv27
  %add68 = add nsw i64 %add67, %conv40
  %add70 = add nsw i64 %add68, %vaarg.addr52.sroa.speculated.off099
  %add72 = add nsw i64 %add70, %vaarg.addr52.sroa.speculated.off64101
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
