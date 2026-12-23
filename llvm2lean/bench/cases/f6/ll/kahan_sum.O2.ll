; ModuleID = 'src/kahan_sum.c'
source_filename = "src/kahan_sum.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local double @kahan(ptr nofree noundef readonly captures(none) %v, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp9 = icmp sgt i32 %n, 0
  br i1 %cmp9, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  %xtraiter = and i64 %wide.trip.count, 3
  %0 = icmp ult i32 %n, 4
  br i1 %0, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %wide.trip.count, 2147483644
  br label %for.body

for.cond.cleanup.loopexit.unr-lcssa:              ; preds = %for.body
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.cond.cleanup, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next.3, %for.cond.cleanup.loopexit.unr-lcssa ]
  %sum.012.epil.init = phi double [ 0.000000e+00, %for.body.preheader ], [ %add.3, %for.cond.cleanup.loopexit.unr-lcssa ]
  %c.011.epil.init = phi double [ 0.000000e+00, %for.body.preheader ], [ %sub2.3, %for.cond.cleanup.loopexit.unr-lcssa ]
  %lcmp.mod15 = icmp ne i64 %xtraiter, 0
  tail call void @llvm.assume(i1 %lcmp.mod15)
  br label %for.body.epil

for.body.epil:                                    ; preds = %for.body.epil, %for.body.epil.preheader
  %indvars.iv.epil = phi i64 [ %indvars.iv.epil.init, %for.body.epil.preheader ], [ %indvars.iv.next.epil, %for.body.epil ]
  %sum.012.epil = phi double [ %sum.012.epil.init, %for.body.epil.preheader ], [ %add.epil, %for.body.epil ]
  %c.011.epil = phi double [ %c.011.epil.init, %for.body.epil.preheader ], [ %sub2.epil, %for.body.epil ]
  %epil.iter = phi i64 [ 0, %for.body.epil.preheader ], [ %epil.iter.next, %for.body.epil ]
  %arrayidx.epil = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.epil
  %1 = load double, ptr %arrayidx.epil, align 8, !tbaa !9
  %sub.epil = fsub double %1, %c.011.epil
  %add.epil = fadd double %sum.012.epil, %sub.epil
  %sub1.epil = fsub double %add.epil, %sum.012.epil
  %sub2.epil = fsub double %sub1.epil, %sub.epil
  %indvars.iv.next.epil = add nuw nsw i64 %indvars.iv.epil, 1
  %epil.iter.next = add i64 %epil.iter, 1
  %epil.iter.cmp.not = icmp eq i64 %epil.iter.next, %xtraiter
  br i1 %epil.iter.cmp.not, label %for.cond.cleanup, label %for.body.epil, !llvm.loop !11

for.cond.cleanup:                                 ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.epil, %entry
  %sum.0.lcssa = phi double [ 0.000000e+00, %entry ], [ %add.3, %for.cond.cleanup.loopexit.unr-lcssa ], [ %add.epil, %for.body.epil ]
  ret double %sum.0.lcssa

for.body:                                         ; preds = %for.body, %for.body.preheader.new
  %indvars.iv = phi i64 [ 0, %for.body.preheader.new ], [ %indvars.iv.next.3, %for.body ]
  %sum.012 = phi double [ 0.000000e+00, %for.body.preheader.new ], [ %add.3, %for.body ]
  %c.011 = phi double [ 0.000000e+00, %for.body.preheader.new ], [ %sub2.3, %for.body ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.3, %for.body ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %2 = load double, ptr %arrayidx, align 8, !tbaa !9
  %sub = fsub double %2, %c.011
  %add = fadd double %sum.012, %sub
  %sub1 = fsub double %add, %sum.012
  %sub2 = fsub double %sub1, %sub
  %3 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %3, i64 8
  %4 = load double, ptr %arrayidx.1, align 8, !tbaa !9
  %sub.1 = fsub double %4, %sub2
  %add.1 = fadd double %add, %sub.1
  %sub1.1 = fsub double %add.1, %add
  %sub2.1 = fsub double %sub1.1, %sub.1
  %5 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.2 = getelementptr inbounds nuw i8, ptr %5, i64 16
  %6 = load double, ptr %arrayidx.2, align 8, !tbaa !9
  %sub.2 = fsub double %6, %sub2.1
  %add.2 = fadd double %add.1, %sub.2
  %sub1.2 = fsub double %add.2, %add.1
  %sub2.2 = fsub double %sub1.2, %sub.2
  %7 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.3 = getelementptr inbounds nuw i8, ptr %7, i64 24
  %8 = load double, ptr %arrayidx.3, align 8, !tbaa !9
  %sub.3 = fsub double %8, %sub2.2
  %add.3 = fadd double %add.2, %sub.3
  %sub1.3 = fsub double %add.3, %add.2
  %sub2.3 = fsub double %sub1.3, %sub.3
  %indvars.iv.next.3 = add nuw nsw i64 %indvars.iv, 4
  %niter.next.3 = add i64 %niter, 4
  %niter.ncmp.3 = icmp eq i64 %niter.next.3, %unroll_iter
  br i1 %niter.ncmp.3, label %for.cond.cleanup.loopexit.unr-lcssa, label %for.body, !llvm.loop !13
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local double @naive(ptr nofree noundef readonly captures(none) %v, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp4 = icmp sgt i32 %n, 0
  br i1 %cmp4, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  %xtraiter = and i64 %wide.trip.count, 7
  %0 = icmp ult i32 %n, 8
  br i1 %0, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %wide.trip.count, 2147483640
  br label %for.body

for.cond.cleanup.loopexit.unr-lcssa:              ; preds = %for.body
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.cond.cleanup, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next.7, %for.cond.cleanup.loopexit.unr-lcssa ]
  %s.05.epil.init = phi double [ 0.000000e+00, %for.body.preheader ], [ %add.7, %for.cond.cleanup.loopexit.unr-lcssa ]
  %lcmp.mod9 = icmp ne i64 %xtraiter, 0
  tail call void @llvm.assume(i1 %lcmp.mod9)
  br label %for.body.epil

for.body.epil:                                    ; preds = %for.body.epil, %for.body.epil.preheader
  %indvars.iv.epil = phi i64 [ %indvars.iv.epil.init, %for.body.epil.preheader ], [ %indvars.iv.next.epil, %for.body.epil ]
  %s.05.epil = phi double [ %s.05.epil.init, %for.body.epil.preheader ], [ %add.epil, %for.body.epil ]
  %epil.iter = phi i64 [ 0, %for.body.epil.preheader ], [ %epil.iter.next, %for.body.epil ]
  %arrayidx.epil = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.epil
  %1 = load double, ptr %arrayidx.epil, align 8, !tbaa !9
  %add.epil = fadd double %s.05.epil, %1
  %indvars.iv.next.epil = add nuw nsw i64 %indvars.iv.epil, 1
  %epil.iter.next = add i64 %epil.iter, 1
  %epil.iter.cmp.not = icmp eq i64 %epil.iter.next, %xtraiter
  br i1 %epil.iter.cmp.not, label %for.cond.cleanup, label %for.body.epil, !llvm.loop !15

for.cond.cleanup:                                 ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.epil, %entry
  %s.0.lcssa = phi double [ 0.000000e+00, %entry ], [ %add.7, %for.cond.cleanup.loopexit.unr-lcssa ], [ %add.epil, %for.body.epil ]
  ret double %s.0.lcssa

for.body:                                         ; preds = %for.body, %for.body.preheader.new
  %indvars.iv = phi i64 [ 0, %for.body.preheader.new ], [ %indvars.iv.next.7, %for.body ]
  %s.05 = phi double [ 0.000000e+00, %for.body.preheader.new ], [ %add.7, %for.body ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.7, %for.body ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %2 = load double, ptr %arrayidx, align 8, !tbaa !9
  %add = fadd double %s.05, %2
  %3 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %3, i64 8
  %4 = load double, ptr %arrayidx.1, align 8, !tbaa !9
  %add.1 = fadd double %add, %4
  %5 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.2 = getelementptr inbounds nuw i8, ptr %5, i64 16
  %6 = load double, ptr %arrayidx.2, align 8, !tbaa !9
  %add.2 = fadd double %add.1, %6
  %7 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.3 = getelementptr inbounds nuw i8, ptr %7, i64 24
  %8 = load double, ptr %arrayidx.3, align 8, !tbaa !9
  %add.3 = fadd double %add.2, %8
  %9 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.4 = getelementptr inbounds nuw i8, ptr %9, i64 32
  %10 = load double, ptr %arrayidx.4, align 8, !tbaa !9
  %add.4 = fadd double %add.3, %10
  %11 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.5 = getelementptr inbounds nuw i8, ptr %11, i64 40
  %12 = load double, ptr %arrayidx.5, align 8, !tbaa !9
  %add.5 = fadd double %add.4, %12
  %13 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.6 = getelementptr inbounds nuw i8, ptr %13, i64 48
  %14 = load double, ptr %arrayidx.6, align 8, !tbaa !9
  %add.6 = fadd double %add.5, %14
  %15 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %arrayidx.7 = getelementptr inbounds nuw i8, ptr %15, i64 56
  %16 = load double, ptr %arrayidx.7, align 8, !tbaa !9
  %add.7 = fadd double %add.6, %16
  %indvars.iv.next.7 = add nuw nsw i64 %indvars.iv, 8
  %niter.next.7 = add i64 %niter, 8
  %niter.ncmp.7 = icmp eq i64 %niter.next.7, %unroll_iter
  br i1 %niter.ncmp.7, label %for.cond.cleanup.loopexit.unr-lcssa, label %for.body, !llvm.loop !16
}

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #2 {
entry:
  %v = alloca [11 x double], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #5
  %conv = sitofp i32 %argc to double
  store double %conv, ptr %v, align 16, !tbaa !9
  %arrayidx2 = getelementptr inbounds nuw i8, ptr %v, i64 8
  store <2 x double> splat (double f0x3C9CD2B297D889BC), ptr %arrayidx2, align 8, !tbaa !9
  %arrayidx2.2 = getelementptr inbounds nuw i8, ptr %v, i64 24
  store <2 x double> splat (double f0x3C9CD2B297D889BC), ptr %arrayidx2.2, align 8, !tbaa !9
  %arrayidx2.4 = getelementptr inbounds nuw i8, ptr %v, i64 40
  store <2 x double> splat (double f0x3C9CD2B297D889BC), ptr %arrayidx2.4, align 8, !tbaa !9
  %arrayidx2.6 = getelementptr inbounds nuw i8, ptr %v, i64 56
  store <2 x double> splat (double f0x3C9CD2B297D889BC), ptr %arrayidx2.6, align 8, !tbaa !9
  %arrayidx2.8 = getelementptr inbounds nuw i8, ptr %v, i64 72
  store <2 x double> splat (double f0x3C9CD2B297D889BC), ptr %arrayidx2.8, align 8, !tbaa !9
  %call = call double @kahan(ptr noundef nonnull %v, i32 noundef 11)
  %call4 = call double @naive(ptr noundef nonnull %v, i32 noundef 11)
  %0 = bitcast double %call to i64
  %shr.i = lshr i64 %0, 32
  %conv.i = trunc nuw i64 %shr.i to i32
  %conv1.i = trunc i64 %0 to i32
  %call.i = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call, i32 noundef %conv.i, i32 noundef %conv1.i)
  %1 = bitcast double %call4 to i64
  %shr.i7 = lshr i64 %1, 32
  %conv.i8 = trunc nuw i64 %shr.i7 to i32
  %conv1.i9 = trunc i64 %1 to i32
  %call.i10 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %call4, i32 noundef %conv.i8, i32 noundef %conv1.i9)
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #5
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #4

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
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
!9 = !{!10, !10, i64 0}
!10 = !{!"double", !7, i64 0}
!11 = distinct !{!11, !12}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !14}
!14 = !{!"llvm.loop.mustprogress"}
!15 = distinct !{!15, !12}
!16 = distinct !{!16, !14}
