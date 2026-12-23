; ModuleID = 'src/nan_compare_ult.c'
source_filename = "src/nan_compare_ult.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [5 x i8] c"NaN \00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"%g \00", align 1
@str = private unnamed_addr constant [4 x i8] c"end\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @make_nan(double noundef %z) local_unnamed_addr #0 {
entry:
  %div = fdiv double %z, %z
  ret double %div
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local range(i32 0, 256) i32 @preds(double noundef %a, double noundef %b) local_unnamed_addr #0 {
entry:
  %cmp = fcmp olt double %a, %b
  %conv = zext i1 %cmp to i32
  %cmp1 = fcmp ole double %a, %b
  %shl3 = select i1 %cmp1, i32 2, i32 0
  %cmp5 = fcmp oeq double %a, %b
  %shl7 = select i1 %cmp5, i32 4, i32 0
  %cmp9 = fcmp une double %a, %b
  %shl11 = select i1 %cmp9, i32 8, i32 0
  %cmp13 = fcmp ogt double %a, %b
  %shl15 = select i1 %cmp13, i32 16, i32 0
  %cmp17 = fcmp oge double %a, %b
  %shl19 = select i1 %cmp17, i32 32, i32 0
  %shl23 = select i1 %cmp, i32 0, i32 64
  %cmp25 = fcmp uno double %a, 0.000000e+00
  %shl27 = select i1 %cmp25, i32 128, i32 0
  %or4 = or disjoint i32 %shl27, %conv
  %or8 = or disjoint i32 %or4, %shl3
  %or12 = or disjoint i32 %or8, %shl7
  %or16 = or disjoint i32 %or12, %shl11
  %or20 = or disjoint i32 %or16, %shl15
  %or24 = or i32 %or20, %shl19
  %or28 = or i32 %or24, %shl23
  ret i32 %or28
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @isort(ptr nofree noundef captures(none) %v, i32 noundef %n) local_unnamed_addr #2 {
entry:
  %cmp28 = icmp sgt i32 %n, 1
  br i1 %cmp28, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  %0 = add nsw i64 %wide.trip.count, -1
  %xtraiter = and i64 %0, 1
  %1 = icmp eq i32 %n, 2
  br i1 %1, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %0, -2
  br label %for.body

for.cond.cleanup.loopexit.unr-lcssa:              ; preds = %while.end.1
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.cond.cleanup, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next.1, %for.cond.cleanup.loopexit.unr-lcssa ]
  %lcmp.mod34 = trunc i64 %0 to i1
  tail call void @llvm.assume(i1 %lcmp.mod34)
  %arrayidx.epil = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.epil.init
  %2 = load double, ptr %arrayidx.epil, align 8, !tbaa !9
  br label %land.rhs.epil

land.rhs.epil:                                    ; preds = %while.body.epil, %for.body.epil.preheader
  %indvars.iv30.epil = phi i64 [ %indvars.iv.epil.init, %for.body.epil.preheader ], [ %indvars.iv.next31.epil, %while.body.epil ]
  %indvars.iv.next31.epil = add nsw i64 %indvars.iv30.epil, -1
  %arrayidx3.epil = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.next31.epil
  %3 = load double, ptr %arrayidx3.epil, align 8, !tbaa !9
  %cmp4.epil = fcmp ult double %2, %3
  br i1 %cmp4.epil, label %while.body.epil, label %while.end.epil

while.body.epil:                                  ; preds = %land.rhs.epil
  %arrayidx8.epil = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv30.epil
  store double %3, ptr %arrayidx8.epil, align 8, !tbaa !9
  %cmp1.epil = icmp sgt i64 %indvars.iv30.epil, 1
  br i1 %cmp1.epil, label %land.rhs.epil, label %while.end.epil, !llvm.loop !11

while.end.epil:                                   ; preds = %while.body.epil, %land.rhs.epil
  %j.0.in.lcssa.epil = phi i64 [ 0, %while.body.epil ], [ %indvars.iv30.epil, %land.rhs.epil ]
  %arrayidx11.epil = getelementptr inbounds [8 x i8], ptr %v, i64 %j.0.in.lcssa.epil
  store double %2, ptr %arrayidx11.epil, align 8, !tbaa !9
  br label %for.cond.cleanup

for.cond.cleanup:                                 ; preds = %while.end.epil, %for.cond.cleanup.loopexit.unr-lcssa, %entry
  ret void

for.body:                                         ; preds = %while.end.1, %for.body.preheader.new
  %indvars.iv = phi i64 [ 1, %for.body.preheader.new ], [ %indvars.iv.next.1, %while.end.1 ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.1, %while.end.1 ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %4 = load double, ptr %arrayidx, align 8, !tbaa !9
  br label %land.rhs

land.rhs:                                         ; preds = %for.body, %while.body
  %indvars.iv30 = phi i64 [ %indvars.iv, %for.body ], [ %indvars.iv.next31, %while.body ]
  %indvars.iv.next31 = add nsw i64 %indvars.iv30, -1
  %arrayidx3 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.next31
  %5 = load double, ptr %arrayidx3, align 8, !tbaa !9
  %cmp4 = fcmp ult double %4, %5
  br i1 %cmp4, label %while.body, label %while.end

while.body:                                       ; preds = %land.rhs
  %arrayidx8 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv30
  store double %5, ptr %arrayidx8, align 8, !tbaa !9
  %cmp1 = icmp sgt i64 %indvars.iv30, 1
  br i1 %cmp1, label %land.rhs, label %while.end, !llvm.loop !11

while.end:                                        ; preds = %while.body, %land.rhs
  %j.0.in.lcssa = phi i64 [ 0, %while.body ], [ %indvars.iv30, %land.rhs ]
  %arrayidx11 = getelementptr inbounds [8 x i8], ptr %v, i64 %j.0.in.lcssa
  store double %4, ptr %arrayidx11, align 8, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx.1 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.next
  %6 = load double, ptr %arrayidx.1, align 8, !tbaa !9
  br label %land.rhs.1

land.rhs.1:                                       ; preds = %while.body.1, %while.end
  %indvars.iv30.1 = phi i64 [ %indvars.iv.next, %while.end ], [ %indvars.iv.next31.1, %while.body.1 ]
  %indvars.iv.next31.1 = add nsw i64 %indvars.iv30.1, -1
  %arrayidx3.1 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.next31.1
  %7 = load double, ptr %arrayidx3.1, align 8, !tbaa !9
  %cmp4.1 = fcmp ult double %6, %7
  br i1 %cmp4.1, label %while.body.1, label %while.end.1

while.body.1:                                     ; preds = %land.rhs.1
  %arrayidx8.1 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv30.1
  store double %7, ptr %arrayidx8.1, align 8, !tbaa !9
  %cmp1.1 = icmp sgt i64 %indvars.iv30.1, 1
  br i1 %cmp1.1, label %land.rhs.1, label %while.end.1, !llvm.loop !11

while.end.1:                                      ; preds = %while.body.1, %land.rhs.1
  %j.0.in.lcssa.1 = phi i64 [ 0, %while.body.1 ], [ %indvars.iv30.1, %land.rhs.1 ]
  %arrayidx11.1 = getelementptr inbounds [8 x i8], ptr %v, i64 %j.0.in.lcssa.1
  store double %6, ptr %arrayidx11.1, align 8, !tbaa !9
  %indvars.iv.next.1 = add nuw nsw i64 %indvars.iv, 2
  %niter.next.1 = add i64 %niter, 2
  %niter.ncmp.1 = icmp eq i64 %niter.next.1, %unroll_iter
  br i1 %niter.ncmp.1, label %for.cond.cleanup.loopexit.unr-lcssa, label %for.body, !llvm.loop !13
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 256) i32 @main() local_unnamed_addr #3 {
entry:
  %v = alloca [6 x double], align 16
  %call = tail call double @make_nan(double noundef 0.000000e+00)
  %call1 = tail call i32 @preds(double noundef %call, double noundef 1.000000e+00)
  %call2 = tail call i32 @preds(double noundef 1.000000e+00, double noundef %call)
  %call3 = tail call i32 @preds(double noundef %call, double noundef %call)
  %call4 = tail call i32 @preds(double noundef 1.000000e+00, double noundef 2.000000e+00)
  %call5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4)
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #7
  %arrayinit.element = getelementptr inbounds nuw i8, ptr %v, i64 8
  store <2 x double> <double 3.000000e+00, double 1.000000e+00>, ptr %v, align 16, !tbaa !9
  %arrayinit.element6 = getelementptr inbounds nuw i8, ptr %v, i64 16
  store double %call, ptr %arrayinit.element6, align 16, !tbaa !9
  %arrayinit.element7 = getelementptr inbounds nuw i8, ptr %v, i64 24
  %arrayinit.element8 = getelementptr inbounds nuw i8, ptr %v, i64 32
  store <2 x double> <double 2.000000e+00, double 5.000000e-01>, ptr %arrayinit.element7, align 8, !tbaa !9
  %arrayinit.element9 = getelementptr inbounds nuw i8, ptr %v, i64 40
  store double %call, ptr %arrayinit.element9, align 8, !tbaa !9
  call void @isort(ptr noundef nonnull %v, i32 noundef 6)
  %0 = load double, ptr %v, align 16, !tbaa !9
  %cmp12 = fcmp uno double %0, 0.000000e+00
  br i1 %cmp12, label %if.then, label %if.else

if.then:                                          ; preds = %entry
  %call13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc

if.else:                                          ; preds = %entry
  %call16 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %0)
  br label %for.inc

for.inc:                                          ; preds = %if.then, %if.else
  %1 = load double, ptr %arrayinit.element, align 8, !tbaa !9
  %cmp12.1 = fcmp uno double %1, 0.000000e+00
  br i1 %cmp12.1, label %if.then.1, label %if.else.1

if.else.1:                                        ; preds = %for.inc
  %call16.1 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %1)
  br label %for.inc.1

if.then.1:                                        ; preds = %for.inc
  %call13.1 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc.1

for.inc.1:                                        ; preds = %if.then.1, %if.else.1
  %2 = load double, ptr %arrayinit.element6, align 16, !tbaa !9
  %cmp12.2 = fcmp uno double %2, 0.000000e+00
  br i1 %cmp12.2, label %if.then.2, label %if.else.2

if.else.2:                                        ; preds = %for.inc.1
  %call16.2 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %2)
  br label %for.inc.2

if.then.2:                                        ; preds = %for.inc.1
  %call13.2 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc.2

for.inc.2:                                        ; preds = %if.then.2, %if.else.2
  %3 = load double, ptr %arrayinit.element7, align 8, !tbaa !9
  %cmp12.3 = fcmp uno double %3, 0.000000e+00
  br i1 %cmp12.3, label %if.then.3, label %if.else.3

if.else.3:                                        ; preds = %for.inc.2
  %call16.3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %3)
  br label %for.inc.3

if.then.3:                                        ; preds = %for.inc.2
  %call13.3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc.3

for.inc.3:                                        ; preds = %if.then.3, %if.else.3
  %4 = load double, ptr %arrayinit.element8, align 16, !tbaa !9
  %cmp12.4 = fcmp uno double %4, 0.000000e+00
  br i1 %cmp12.4, label %if.then.4, label %if.else.4

if.else.4:                                        ; preds = %for.inc.3
  %call16.4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %4)
  br label %for.inc.4

if.then.4:                                        ; preds = %for.inc.3
  %call13.4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc.4

for.inc.4:                                        ; preds = %if.then.4, %if.else.4
  %5 = load double, ptr %arrayinit.element9, align 8, !tbaa !9
  %cmp12.5 = fcmp uno double %5, 0.000000e+00
  br i1 %cmp12.5, label %if.then.5, label %if.else.5

if.else.5:                                        ; preds = %for.inc.4
  %call16.5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %5)
  br label %for.inc.5

if.then.5:                                        ; preds = %for.inc.4
  %call13.5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc.5

for.inc.5:                                        ; preds = %if.then.5, %if.else.5
  %puts = tail call i32 @puts(ptr nonnull dereferenceable(1) @str)
  %add = add nuw nsw i32 %call2, %call1
  %add18 = add nuw nsw i32 %add, %call3
  %add19 = add nuw nsw i32 %add18, %call4
  %and = and i32 %add19, 255
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #7
  ret i32 %and
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: nofree nounwind
declare noundef i32 @puts(ptr noundef readonly captures(none)) local_unnamed_addr #5

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #6

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nofree nounwind }
attributes #6 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #7 = { nounwind }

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
!12 = !{!"llvm.loop.mustprogress"}
!13 = distinct !{!13, !12}
