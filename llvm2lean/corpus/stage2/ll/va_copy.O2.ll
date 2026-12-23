; ModuleID = 'src/va_copy.c'
source_filename = "src/va_copy.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.__va_list_tag = type { i32, i32, ptr, ptr }

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %call = tail call i32 (i32, ...) @twice(i32 poison, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i32 noundef 6, i32 noundef 7, i32 noundef 8)
  ret i32 %call
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn uwtable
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
  %overflow_arg_area4364 = phi ptr [ %overflow_arg_area.next, %vaarg.end.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end ]
  %overflow_arg_area.next.1 = getelementptr i8, ptr %overflow_arg_area4364, i64 8
  store ptr %overflow_arg_area.next.1, ptr %overflow_arg_area_p, align 8
  %7 = load i32, ptr %overflow_arg_area4364, align 4, !tbaa !9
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
  %overflow_arg_area43.170 = phi ptr [ %overflow_arg_area.next.1, %vaarg.end.1.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.1 ]
  %13 = phi i32 [ %6, %vaarg.end.1.thread ], [ %5, %vaarg.end.1 ]
  %overflow_arg_area.next.2 = getelementptr i8, ptr %overflow_arg_area43.170, i64 8
  store ptr %overflow_arg_area.next.2, ptr %overflow_arg_area_p, align 8
  %14 = load i32, ptr %overflow_arg_area43.170, align 4, !tbaa !9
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
  %overflow_arg_area43.276 = phi ptr [ %overflow_arg_area.next.2, %vaarg.end.2.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.2 ]
  %20 = phi i32 [ %13, %vaarg.end.2.thread ], [ %5, %vaarg.end.2 ]
  %21 = phi i32 [ %12, %vaarg.end.2.thread ], [ %11, %vaarg.end.2 ]
  %overflow_arg_area.next.3 = getelementptr i8, ptr %overflow_arg_area43.276, i64 8
  store ptr %overflow_arg_area.next.3, ptr %overflow_arg_area_p, align 8
  %22 = load i32, ptr %overflow_arg_area43.276, align 4, !tbaa !9
  br label %vaarg.end.4.thread

vaarg.end.3:                                      ; preds = %vaarg.end.2
  %23 = zext nneg i32 %17 to i64
  %24 = getelementptr i8, ptr %reg_save_area, i64 %23
  %25 = or disjoint i32 %ap.promoted, 32
  store i32 %25, ptr %ap, align 16
  %26 = load i32, ptr %24, align 4, !tbaa !9
  %fits_in_gp.4 = icmp samesign ult i32 %25, 41
  br i1 %fits_in_gp.4, label %vaarg.end.4, label %vaarg.end.4.thread

vaarg.end.4.thread:                               ; preds = %vaarg.end.3, %vaarg.end.3.thread
  %27 = phi i32 [ %22, %vaarg.end.3.thread ], [ %26, %vaarg.end.3 ]
  %overflow_arg_area43.382 = phi ptr [ %overflow_arg_area.next.3, %vaarg.end.3.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.3 ]
  %28 = phi i32 [ %21, %vaarg.end.3.thread ], [ %11, %vaarg.end.3 ]
  %29 = phi i32 [ %20, %vaarg.end.3.thread ], [ %5, %vaarg.end.3 ]
  %30 = phi i32 [ %19, %vaarg.end.3.thread ], [ %18, %vaarg.end.3 ]
  %overflow_arg_area.next.4 = getelementptr i8, ptr %overflow_arg_area43.382, i64 8
  store ptr %overflow_arg_area.next.4, ptr %overflow_arg_area_p, align 8
  %31 = load i32, ptr %overflow_arg_area43.382, align 4, !tbaa !9
  br label %vaarg.in_mem.5

vaarg.end.4:                                      ; preds = %vaarg.end.3
  %32 = zext nneg i32 %25 to i64
  %33 = getelementptr i8, ptr %reg_save_area, i64 %32
  %34 = add nuw nsw i32 %ap.promoted, 40
  store i32 %34, ptr %ap, align 16
  %35 = icmp eq i32 %ap.promoted, 0
  %36 = load i32, ptr %33, align 4, !tbaa !9
  br i1 %35, label %vaarg.in_reg.5, label %vaarg.in_mem.5

vaarg.in_mem.5:                                   ; preds = %vaarg.end.4.thread, %vaarg.end.4
  %37 = phi i32 [ %31, %vaarg.end.4.thread ], [ %36, %vaarg.end.4 ]
  %overflow_arg_area43.486 = phi ptr [ %overflow_arg_area.next.4, %vaarg.end.4.thread ], [ %overflow_arg_area_p.promoted, %vaarg.end.4 ]
  %38 = phi i32 [ %30, %vaarg.end.4.thread ], [ %18, %vaarg.end.4 ]
  %39 = phi i32 [ %29, %vaarg.end.4.thread ], [ %5, %vaarg.end.4 ]
  %40 = phi i32 [ %28, %vaarg.end.4.thread ], [ %11, %vaarg.end.4 ]
  %41 = phi i32 [ %27, %vaarg.end.4.thread ], [ %26, %vaarg.end.4 ]
  %overflow_arg_area.next.5 = getelementptr i8, ptr %overflow_arg_area43.486, i64 8
  store ptr %overflow_arg_area.next.5, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.7

vaarg.in_reg.5:                                   ; preds = %vaarg.end.4
  %42 = getelementptr i8, ptr %reg_save_area, i64 40
  store i32 48, ptr %ap, align 16
  br label %vaarg.end.7

vaarg.end.7:                                      ; preds = %vaarg.in_reg.5, %vaarg.in_mem.5
  %43 = phi i32 [ %36, %vaarg.in_reg.5 ], [ %37, %vaarg.in_mem.5 ]
  %44 = phi i32 [ %18, %vaarg.in_reg.5 ], [ %38, %vaarg.in_mem.5 ]
  %45 = phi i32 [ %5, %vaarg.in_reg.5 ], [ %39, %vaarg.in_mem.5 ]
  %46 = phi i32 [ %11, %vaarg.in_reg.5 ], [ %40, %vaarg.in_mem.5 ]
  %47 = phi i32 [ %26, %vaarg.in_reg.5 ], [ %41, %vaarg.in_mem.5 ]
  %overflow_arg_area43.5 = phi ptr [ %overflow_arg_area_p.promoted, %vaarg.in_reg.5 ], [ %overflow_arg_area.next.5, %vaarg.in_mem.5 ]
  %vaarg.addr.5 = phi ptr [ %42, %vaarg.in_reg.5 ], [ %overflow_arg_area43.486, %vaarg.in_mem.5 ]
  %48 = load i32, ptr %vaarg.addr.5, align 4, !tbaa !9
  %overflow_arg_area.next.6 = getelementptr i8, ptr %overflow_arg_area43.5, i64 8
  store ptr %overflow_arg_area.next.6, ptr %overflow_arg_area_p, align 8
  %49 = load i32, ptr %overflow_arg_area43.5, align 4, !tbaa !9
  %overflow_arg_area.next.7 = getelementptr i8, ptr %overflow_arg_area43.5, i64 16
  store ptr %overflow_arg_area.next.7, ptr %overflow_arg_area_p, align 8
  %50 = load i32, ptr %overflow_arg_area.next.6, align 4, !tbaa !9
  %aq.promoted = load i32, ptr %aq, align 16
  %overflow_arg_area_p16 = getelementptr inbounds nuw i8, ptr %aq, i64 8
  %51 = getelementptr inbounds nuw i8, ptr %aq, i64 16
  %reg_save_area14 = load ptr, ptr %51, align 16
  %overflow_arg_area_p16.promoted = load ptr, ptr %overflow_arg_area_p16, align 8
  %fits_in_gp12 = icmp ult i32 %aq.promoted, 41
  br i1 %fits_in_gp12, label %vaarg.end19, label %vaarg.end19.thread

vaarg.end.thread.i:                               ; preds = %vaarg.end19.7
  %overflow_arg_area.i = load ptr, ptr %overflow_arg_area_p, align 8
  %overflow_arg_area.next.i = getelementptr i8, ptr %overflow_arg_area.i, i64 8
  store ptr %overflow_arg_area.next.i, ptr %overflow_arg_area_p, align 8
  %52 = load i32, ptr %overflow_arg_area.i, align 4, !tbaa !9
  br label %vaarg.end.1.thread.i

vaarg.end.i:                                      ; preds = %vaarg.end19.7
  %reg_save_area.i = load ptr, ptr %0, align 16
  %53 = zext nneg i32 %ap.promoted.i to i64
  %54 = getelementptr i8, ptr %reg_save_area.i, i64 %53
  %55 = add nuw nsw i32 %ap.promoted.i, 8
  store i32 %55, ptr %ap, align 16
  %56 = load i32, ptr %54, align 4, !tbaa !9
  %fits_in_gp.1.i = icmp samesign ult i32 %ap.promoted.i, 33
  br i1 %fits_in_gp.1.i, label %vaarg.end.1.i, label %vaarg.end.i.vaarg.end.1.thread.i_crit_edge

vaarg.end.i.vaarg.end.1.thread.i_crit_edge:       ; preds = %vaarg.end.i
  %overflow_arg_area.1.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.1.thread.i

vaarg.end.1.thread.i:                             ; preds = %vaarg.end.i.vaarg.end.1.thread.i_crit_edge, %vaarg.end.thread.i
  %overflow_arg_area.1.i = phi ptr [ %overflow_arg_area.next.i, %vaarg.end.thread.i ], [ %overflow_arg_area.1.i.pre, %vaarg.end.i.vaarg.end.1.thread.i_crit_edge ]
  %57 = phi i32 [ %52, %vaarg.end.thread.i ], [ %56, %vaarg.end.i.vaarg.end.1.thread.i_crit_edge ]
  %overflow_arg_area.next.1.i = getelementptr i8, ptr %overflow_arg_area.1.i, i64 8
  store ptr %overflow_arg_area.next.1.i, ptr %overflow_arg_area_p, align 8
  %58 = load i32, ptr %overflow_arg_area.1.i, align 4, !tbaa !9
  br label %vaarg.end.2.thread.i

vaarg.end.1.i:                                    ; preds = %vaarg.end.i
  %59 = zext nneg i32 %55 to i64
  %60 = getelementptr i8, ptr %reg_save_area.i, i64 %59
  %61 = add nuw nsw i32 %ap.promoted.i, 16
  store i32 %61, ptr %ap, align 16
  %62 = load i32, ptr %60, align 4, !tbaa !9
  %fits_in_gp.2.i = icmp samesign ult i32 %ap.promoted.i, 25
  br i1 %fits_in_gp.2.i, label %vaarg.end.2.i, label %vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge

vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge:     ; preds = %vaarg.end.1.i
  %overflow_arg_area.2.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.2.thread.i

vaarg.end.2.thread.i:                             ; preds = %vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge, %vaarg.end.1.thread.i
  %overflow_arg_area.2.i = phi ptr [ %overflow_arg_area.next.1.i, %vaarg.end.1.thread.i ], [ %overflow_arg_area.2.i.pre, %vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge ]
  %63 = phi i32 [ %58, %vaarg.end.1.thread.i ], [ %62, %vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge ]
  %64 = phi i32 [ %57, %vaarg.end.1.thread.i ], [ %56, %vaarg.end.1.i.vaarg.end.2.thread.i_crit_edge ]
  %overflow_arg_area.next.2.i = getelementptr i8, ptr %overflow_arg_area.2.i, i64 8
  store ptr %overflow_arg_area.next.2.i, ptr %overflow_arg_area_p, align 8
  %65 = load i32, ptr %overflow_arg_area.2.i, align 4, !tbaa !9
  br label %vaarg.end.3.thread.i

vaarg.end.2.i:                                    ; preds = %vaarg.end.1.i
  %66 = zext nneg i32 %61 to i64
  %67 = getelementptr i8, ptr %reg_save_area.i, i64 %66
  %68 = add nuw nsw i32 %ap.promoted.i, 24
  store i32 %68, ptr %ap, align 16
  %69 = load i32, ptr %67, align 4, !tbaa !9
  %fits_in_gp.3.i = icmp samesign ult i32 %ap.promoted.i, 17
  br i1 %fits_in_gp.3.i, label %vaarg.end.3.i, label %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge

vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge:     ; preds = %vaarg.end.2.i
  %overflow_arg_area.3.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.3.thread.i

vaarg.end.3.thread.i:                             ; preds = %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge, %vaarg.end.2.thread.i
  %overflow_arg_area.3.i = phi ptr [ %overflow_arg_area.next.2.i, %vaarg.end.2.thread.i ], [ %overflow_arg_area.3.i.pre, %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge ]
  %70 = phi i32 [ %65, %vaarg.end.2.thread.i ], [ %69, %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge ]
  %71 = phi i32 [ %64, %vaarg.end.2.thread.i ], [ %56, %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge ]
  %72 = phi i32 [ %63, %vaarg.end.2.thread.i ], [ %62, %vaarg.end.2.i.vaarg.end.3.thread.i_crit_edge ]
  %overflow_arg_area.next.3.i = getelementptr i8, ptr %overflow_arg_area.3.i, i64 8
  store ptr %overflow_arg_area.next.3.i, ptr %overflow_arg_area_p, align 8
  %73 = load i32, ptr %overflow_arg_area.3.i, align 4, !tbaa !9
  br label %vaarg.end.4.thread.i

vaarg.end.3.i:                                    ; preds = %vaarg.end.2.i
  %74 = zext nneg i32 %68 to i64
  %75 = getelementptr i8, ptr %reg_save_area.i, i64 %74
  %76 = or disjoint i32 %ap.promoted.i, 32
  store i32 %76, ptr %ap, align 16
  %77 = load i32, ptr %75, align 4, !tbaa !9
  %fits_in_gp.4.i = icmp samesign ult i32 %76, 41
  br i1 %fits_in_gp.4.i, label %vaarg.end.4.i, label %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge

vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge:     ; preds = %vaarg.end.3.i
  %overflow_arg_area.4.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vaarg.end.4.thread.i

vaarg.end.4.thread.i:                             ; preds = %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge, %vaarg.end.3.thread.i
  %overflow_arg_area.4.i = phi ptr [ %overflow_arg_area.next.3.i, %vaarg.end.3.thread.i ], [ %overflow_arg_area.4.i.pre, %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge ]
  %78 = phi i32 [ %73, %vaarg.end.3.thread.i ], [ %77, %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge ]
  %79 = phi i32 [ %72, %vaarg.end.3.thread.i ], [ %62, %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge ]
  %80 = phi i32 [ %71, %vaarg.end.3.thread.i ], [ %56, %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge ]
  %81 = phi i32 [ %70, %vaarg.end.3.thread.i ], [ %69, %vaarg.end.3.i.vaarg.end.4.thread.i_crit_edge ]
  %overflow_arg_area.next.4.i = getelementptr i8, ptr %overflow_arg_area.4.i, i64 8
  store ptr %overflow_arg_area.next.4.i, ptr %overflow_arg_area_p, align 8
  %82 = load i32, ptr %overflow_arg_area.4.i, align 4, !tbaa !9
  br label %vaarg.in_mem.5.i

vaarg.end.4.i:                                    ; preds = %vaarg.end.3.i
  %83 = zext nneg i32 %76 to i64
  %84 = getelementptr i8, ptr %reg_save_area.i, i64 %83
  %85 = add nuw nsw i32 %ap.promoted.i, 40
  store i32 %85, ptr %ap, align 16
  %86 = icmp eq i32 %ap.promoted.i, 0
  %87 = load i32, ptr %84, align 4, !tbaa !9
  br i1 %86, label %vaarg.in_reg.5.i, label %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge

vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge:         ; preds = %vaarg.end.4.i
  %overflow_arg_area.5.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vaarg.in_mem.5.i

vaarg.in_mem.5.i:                                 ; preds = %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge, %vaarg.end.4.thread.i
  %overflow_arg_area.5.i = phi ptr [ %overflow_arg_area.next.4.i, %vaarg.end.4.thread.i ], [ %overflow_arg_area.5.i.pre, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %88 = phi i32 [ %82, %vaarg.end.4.thread.i ], [ %87, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %89 = phi i32 [ %81, %vaarg.end.4.thread.i ], [ %69, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %90 = phi i32 [ %80, %vaarg.end.4.thread.i ], [ %56, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %91 = phi i32 [ %79, %vaarg.end.4.thread.i ], [ %62, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %92 = phi i32 [ %78, %vaarg.end.4.thread.i ], [ %77, %vaarg.end.4.i.vaarg.in_mem.5.i_crit_edge ]
  %overflow_arg_area.next.5.i = getelementptr i8, ptr %overflow_arg_area.5.i, i64 8
  store ptr %overflow_arg_area.next.5.i, ptr %overflow_arg_area_p, align 8
  br label %vsum.exit

vaarg.in_reg.5.i:                                 ; preds = %vaarg.end.4.i
  %93 = getelementptr i8, ptr %reg_save_area.i, i64 40
  store i32 48, ptr %ap, align 16
  %overflow_arg_area.6.i.pre = load ptr, ptr %overflow_arg_area_p, align 8
  br label %vsum.exit

vsum.exit:                                        ; preds = %vaarg.in_mem.5.i, %vaarg.in_reg.5.i
  %overflow_arg_area.6.i = phi ptr [ %overflow_arg_area.6.i.pre, %vaarg.in_reg.5.i ], [ %overflow_arg_area.next.5.i, %vaarg.in_mem.5.i ]
  %94 = phi i32 [ %87, %vaarg.in_reg.5.i ], [ %88, %vaarg.in_mem.5.i ]
  %95 = phi i32 [ %69, %vaarg.in_reg.5.i ], [ %89, %vaarg.in_mem.5.i ]
  %96 = phi i32 [ %56, %vaarg.in_reg.5.i ], [ %90, %vaarg.in_mem.5.i ]
  %97 = phi i32 [ %62, %vaarg.in_reg.5.i ], [ %91, %vaarg.in_mem.5.i ]
  %98 = phi i32 [ %77, %vaarg.in_reg.5.i ], [ %92, %vaarg.in_mem.5.i ]
  %vaarg.addr.5.i = phi ptr [ %93, %vaarg.in_reg.5.i ], [ %overflow_arg_area.5.i, %vaarg.in_mem.5.i ]
  %add.1 = add nsw i32 %46, %45
  %add.2 = add nsw i32 %44, %add.1
  %add.3 = add nsw i32 %47, %add.2
  %add.4 = add nsw i32 %43, %add.3
  %add.5 = add nsw i32 %48, %add.4
  %add.6 = add nsw i32 %49, %add.5
  %add.7 = add nsw i32 %50, %add.6
  %add21 = add nsw i32 %146, %add.7
  %add21.1 = add nsw i32 %147, %add21
  %add21.2 = add nsw i32 %145, %add21.1
  %add21.3 = add nsw i32 %148, %add21.2
  %add21.4 = add nsw i32 %144, %add21.3
  %add21.5 = add nsw i32 %149, %add21.4
  %add21.6 = add nsw i32 %150, %add21.5
  %add21.7 = add nsw i32 %151, %add21.6
  %99 = load i32, ptr %vaarg.addr.5.i, align 4, !tbaa !9
  %overflow_arg_area.next.6.i = getelementptr i8, ptr %overflow_arg_area.6.i, i64 8
  store ptr %overflow_arg_area.next.6.i, ptr %overflow_arg_area_p, align 8
  %100 = load i32, ptr %overflow_arg_area.6.i, align 4, !tbaa !9
  %overflow_arg_area.next.7.i = getelementptr i8, ptr %overflow_arg_area.6.i, i64 16
  store ptr %overflow_arg_area.next.7.i, ptr %overflow_arg_area_p, align 8
  %101 = load i32, ptr %overflow_arg_area.next.6.i, align 4, !tbaa !9
  %add.1.i = add i32 %94, %add21.7
  %add.2.i = add i32 %add.1.i, %95
  %add.3.i = add i32 %add.2.i, %96
  %add.4.i = add i32 %add.3.i, %97
  %add.5.i = add i32 %add.4.i, %98
  %add.6.i = add i32 %add.5.i, %99
  %add.7.i = add i32 %add.6.i, %100
  %add29 = add i32 %add.7.i, %101
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.lifetime.end.p0(ptr nonnull %aq) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %ap) #3
  ret i32 %add29

vaarg.end19.thread:                               ; preds = %vaarg.end.7
  %overflow_arg_area.next18 = getelementptr i8, ptr %overflow_arg_area_p16.promoted, i64 8
  store ptr %overflow_arg_area.next18, ptr %overflow_arg_area_p16, align 8
  %102 = load i32, ptr %overflow_arg_area_p16.promoted, align 4, !tbaa !9
  br label %vaarg.end19.1.thread

vaarg.end19:                                      ; preds = %vaarg.end.7
  %103 = zext nneg i32 %aq.promoted to i64
  %104 = getelementptr i8, ptr %reg_save_area14, i64 %103
  %105 = add nuw nsw i32 %aq.promoted, 8
  store i32 %105, ptr %aq, align 16
  %106 = load i32, ptr %104, align 4, !tbaa !9
  %fits_in_gp12.1 = icmp ult i32 %aq.promoted, 33
  br i1 %fits_in_gp12.1, label %vaarg.end19.1, label %vaarg.end19.1.thread

vaarg.end19.1.thread:                             ; preds = %vaarg.end19, %vaarg.end19.thread
  %107 = phi i32 [ %102, %vaarg.end19.thread ], [ %106, %vaarg.end19 ]
  %overflow_arg_area175091 = phi ptr [ %overflow_arg_area.next18, %vaarg.end19.thread ], [ %overflow_arg_area_p16.promoted, %vaarg.end19 ]
  %overflow_arg_area.next18.1 = getelementptr i8, ptr %overflow_arg_area175091, i64 8
  store ptr %overflow_arg_area.next18.1, ptr %overflow_arg_area_p16, align 8
  %108 = load i32, ptr %overflow_arg_area175091, align 4, !tbaa !9
  br label %vaarg.end19.2.thread

vaarg.end19.1:                                    ; preds = %vaarg.end19
  %109 = zext nneg i32 %105 to i64
  %110 = getelementptr i8, ptr %reg_save_area14, i64 %109
  %111 = add nuw nsw i32 %aq.promoted, 16
  store i32 %111, ptr %aq, align 16
  %112 = load i32, ptr %110, align 4, !tbaa !9
  %fits_in_gp12.2 = icmp ult i32 %aq.promoted, 25
  br i1 %fits_in_gp12.2, label %vaarg.end19.2, label %vaarg.end19.2.thread

vaarg.end19.2.thread:                             ; preds = %vaarg.end19.1, %vaarg.end19.1.thread
  %113 = phi i32 [ %108, %vaarg.end19.1.thread ], [ %112, %vaarg.end19.1 ]
  %overflow_arg_area1750.197 = phi ptr [ %overflow_arg_area.next18.1, %vaarg.end19.1.thread ], [ %overflow_arg_area_p16.promoted, %vaarg.end19.1 ]
  %114 = phi i32 [ %107, %vaarg.end19.1.thread ], [ %106, %vaarg.end19.1 ]
  %overflow_arg_area.next18.2 = getelementptr i8, ptr %overflow_arg_area1750.197, i64 8
  store ptr %overflow_arg_area.next18.2, ptr %overflow_arg_area_p16, align 8
  %115 = load i32, ptr %overflow_arg_area1750.197, align 4, !tbaa !9
  br label %vaarg.end19.3.thread

vaarg.end19.2:                                    ; preds = %vaarg.end19.1
  %116 = zext nneg i32 %111 to i64
  %117 = getelementptr i8, ptr %reg_save_area14, i64 %116
  %118 = add nuw nsw i32 %aq.promoted, 24
  store i32 %118, ptr %aq, align 16
  %119 = load i32, ptr %117, align 4, !tbaa !9
  %fits_in_gp12.3 = icmp ult i32 %aq.promoted, 17
  br i1 %fits_in_gp12.3, label %vaarg.end19.3, label %vaarg.end19.3.thread

vaarg.end19.3.thread:                             ; preds = %vaarg.end19.2, %vaarg.end19.2.thread
  %120 = phi i32 [ %115, %vaarg.end19.2.thread ], [ %119, %vaarg.end19.2 ]
  %overflow_arg_area1750.2103 = phi ptr [ %overflow_arg_area.next18.2, %vaarg.end19.2.thread ], [ %overflow_arg_area_p16.promoted, %vaarg.end19.2 ]
  %121 = phi i32 [ %114, %vaarg.end19.2.thread ], [ %106, %vaarg.end19.2 ]
  %122 = phi i32 [ %113, %vaarg.end19.2.thread ], [ %112, %vaarg.end19.2 ]
  %overflow_arg_area.next18.3 = getelementptr i8, ptr %overflow_arg_area1750.2103, i64 8
  store ptr %overflow_arg_area.next18.3, ptr %overflow_arg_area_p16, align 8
  %123 = load i32, ptr %overflow_arg_area1750.2103, align 4, !tbaa !9
  br label %vaarg.end19.4.thread

vaarg.end19.3:                                    ; preds = %vaarg.end19.2
  %124 = zext nneg i32 %118 to i64
  %125 = getelementptr i8, ptr %reg_save_area14, i64 %124
  %126 = or disjoint i32 %aq.promoted, 32
  store i32 %126, ptr %aq, align 16
  %127 = load i32, ptr %125, align 4, !tbaa !9
  %fits_in_gp12.4 = icmp samesign ult i32 %126, 41
  br i1 %fits_in_gp12.4, label %vaarg.end19.4, label %vaarg.end19.4.thread

vaarg.end19.4.thread:                             ; preds = %vaarg.end19.3, %vaarg.end19.3.thread
  %128 = phi i32 [ %123, %vaarg.end19.3.thread ], [ %127, %vaarg.end19.3 ]
  %overflow_arg_area1750.3109 = phi ptr [ %overflow_arg_area.next18.3, %vaarg.end19.3.thread ], [ %overflow_arg_area_p16.promoted, %vaarg.end19.3 ]
  %129 = phi i32 [ %122, %vaarg.end19.3.thread ], [ %112, %vaarg.end19.3 ]
  %130 = phi i32 [ %121, %vaarg.end19.3.thread ], [ %106, %vaarg.end19.3 ]
  %131 = phi i32 [ %120, %vaarg.end19.3.thread ], [ %119, %vaarg.end19.3 ]
  %overflow_arg_area.next18.4 = getelementptr i8, ptr %overflow_arg_area1750.3109, i64 8
  store ptr %overflow_arg_area.next18.4, ptr %overflow_arg_area_p16, align 8
  %132 = load i32, ptr %overflow_arg_area1750.3109, align 4, !tbaa !9
  br label %vaarg.in_mem15.5

vaarg.end19.4:                                    ; preds = %vaarg.end19.3
  %133 = zext nneg i32 %126 to i64
  %134 = getelementptr i8, ptr %reg_save_area14, i64 %133
  %135 = add nuw nsw i32 %aq.promoted, 40
  store i32 %135, ptr %aq, align 16
  %136 = icmp eq i32 %aq.promoted, 0
  %137 = load i32, ptr %134, align 4, !tbaa !9
  br i1 %136, label %vaarg.in_reg13.5, label %vaarg.in_mem15.5

vaarg.in_mem15.5:                                 ; preds = %vaarg.end19.4.thread, %vaarg.end19.4
  %138 = phi i32 [ %132, %vaarg.end19.4.thread ], [ %137, %vaarg.end19.4 ]
  %overflow_arg_area1750.4113 = phi ptr [ %overflow_arg_area.next18.4, %vaarg.end19.4.thread ], [ %overflow_arg_area_p16.promoted, %vaarg.end19.4 ]
  %139 = phi i32 [ %131, %vaarg.end19.4.thread ], [ %119, %vaarg.end19.4 ]
  %140 = phi i32 [ %130, %vaarg.end19.4.thread ], [ %106, %vaarg.end19.4 ]
  %141 = phi i32 [ %129, %vaarg.end19.4.thread ], [ %112, %vaarg.end19.4 ]
  %142 = phi i32 [ %128, %vaarg.end19.4.thread ], [ %127, %vaarg.end19.4 ]
  %overflow_arg_area.next18.5 = getelementptr i8, ptr %overflow_arg_area1750.4113, i64 8
  store ptr %overflow_arg_area.next18.5, ptr %overflow_arg_area_p16, align 8
  br label %vaarg.end19.7

vaarg.in_reg13.5:                                 ; preds = %vaarg.end19.4
  %143 = getelementptr i8, ptr %reg_save_area14, i64 40
  store i32 48, ptr %aq, align 16
  br label %vaarg.end19.7

vaarg.end19.7:                                    ; preds = %vaarg.in_reg13.5, %vaarg.in_mem15.5
  %144 = phi i32 [ %137, %vaarg.in_reg13.5 ], [ %138, %vaarg.in_mem15.5 ]
  %145 = phi i32 [ %119, %vaarg.in_reg13.5 ], [ %139, %vaarg.in_mem15.5 ]
  %146 = phi i32 [ %106, %vaarg.in_reg13.5 ], [ %140, %vaarg.in_mem15.5 ]
  %147 = phi i32 [ %112, %vaarg.in_reg13.5 ], [ %141, %vaarg.in_mem15.5 ]
  %148 = phi i32 [ %127, %vaarg.in_reg13.5 ], [ %142, %vaarg.in_mem15.5 ]
  %overflow_arg_area1750.5 = phi ptr [ %overflow_arg_area_p16.promoted, %vaarg.in_reg13.5 ], [ %overflow_arg_area.next18.5, %vaarg.in_mem15.5 ]
  %vaarg.addr20.5 = phi ptr [ %143, %vaarg.in_reg13.5 ], [ %overflow_arg_area1750.4113, %vaarg.in_mem15.5 ]
  %149 = load i32, ptr %vaarg.addr20.5, align 4, !tbaa !9
  %overflow_arg_area.next18.6 = getelementptr i8, ptr %overflow_arg_area1750.5, i64 8
  store ptr %overflow_arg_area.next18.6, ptr %overflow_arg_area_p16, align 8
  %150 = load i32, ptr %overflow_arg_area1750.5, align 4, !tbaa !9
  %overflow_arg_area.next18.7 = getelementptr i8, ptr %overflow_arg_area1750.5, i64 16
  store ptr %overflow_arg_area.next18.7, ptr %overflow_arg_area_p16, align 8
  %151 = load i32, ptr %overflow_arg_area.next18.6, align 4, !tbaa !9
  call void @llvm.va_end.p0(ptr nonnull %aq)
  call void @llvm.va_end.p0(ptr nonnull %ap)
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %ap.promoted.i = load i32, ptr %ap, align 16
  %fits_in_gp.i = icmp ult i32 %ap.promoted.i, 41
  br i1 %fits_in_gp.i, label %vaarg.end.i, label %vaarg.end.thread.i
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
!9 = !{!6, !6, i64 0}
