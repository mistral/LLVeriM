; ModuleID = 'src/partition.c'
source_filename = "src/partition.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [7 x i32] [i32 9, i32 2, i32 7, i32 4, i32 1, i32 8, i32 3], align 16

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local i32 @partition(ptr nofree noundef captures(none) %a, i32 noundef %n, i32 noundef %pivot) local_unnamed_addr #0 {
entry:
  %cmp22.not = icmp eq i32 %n, 0
  br i1 %cmp22.not, label %for.cond.cleanup, label %for.body.preheader

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext i32 %n to i64
  %xtraiter = and i64 %wide.trip.count, 1
  %0 = icmp eq i32 %n, 1
  br i1 %0, label %for.body.epil.preheader, label %for.body.preheader.new

for.body.preheader.new:                           ; preds = %for.body.preheader
  %unroll_iter = and i64 %wide.trip.count, 4294967294
  br label %for.body

for.cond.cleanup.loopexit.unr-lcssa:              ; preds = %for.inc.1
  %lcmp.mod.not = icmp eq i64 %xtraiter, 0
  br i1 %lcmp.mod.not, label %for.cond.cleanup, label %for.body.epil.preheader

for.body.epil.preheader:                          ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %for.body.preheader
  %indvars.iv.epil.init = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next.1, %for.cond.cleanup.loopexit.unr-lcssa ]
  %k.024.epil.init = phi i32 [ 0, %for.body.preheader ], [ %k.1.1, %for.cond.cleanup.loopexit.unr-lcssa ]
  %lcmp.mod27 = trunc i32 %n to i1
  tail call void @llvm.assume(i1 %lcmp.mod27)
  %arrayidx.epil = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv.epil.init
  %1 = load i32, ptr %arrayidx.epil, align 4, !tbaa !9
  %cmp1.epil = icmp slt i32 %1, %pivot
  br i1 %cmp1.epil, label %if.then.epil, label %for.cond.cleanup

if.then.epil:                                     ; preds = %for.body.epil.preheader
  %idxprom4.epil = zext i32 %k.024.epil.init to i64
  %arrayidx5.epil = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %idxprom4.epil
  %2 = load i32, ptr %arrayidx5.epil, align 4, !tbaa !9
  store i32 %2, ptr %arrayidx.epil, align 4, !tbaa !9
  store i32 %1, ptr %arrayidx5.epil, align 4, !tbaa !9
  %inc.epil = add i32 %k.024.epil.init, 1
  br label %for.cond.cleanup

for.cond.cleanup:                                 ; preds = %for.cond.cleanup.loopexit.unr-lcssa, %if.then.epil, %for.body.epil.preheader, %entry
  %k.0.lcssa = phi i32 [ 0, %entry ], [ %k.1.1, %for.cond.cleanup.loopexit.unr-lcssa ], [ %inc.epil, %if.then.epil ], [ %k.024.epil.init, %for.body.epil.preheader ]
  ret i32 %k.0.lcssa

for.body:                                         ; preds = %for.inc.1, %for.body.preheader.new
  %indvars.iv = phi i64 [ 0, %for.body.preheader.new ], [ %indvars.iv.next.1, %for.inc.1 ]
  %k.024 = phi i32 [ 0, %for.body.preheader.new ], [ %k.1.1, %for.inc.1 ]
  %niter = phi i64 [ 0, %for.body.preheader.new ], [ %niter.next.1, %for.inc.1 ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %3 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %cmp1 = icmp slt i32 %3, %pivot
  br i1 %cmp1, label %if.then, label %for.inc

if.then:                                          ; preds = %for.body
  %idxprom4 = zext i32 %k.024 to i64
  %arrayidx5 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %idxprom4
  %4 = load i32, ptr %arrayidx5, align 4, !tbaa !9
  store i32 %4, ptr %arrayidx, align 4, !tbaa !9
  store i32 %3, ptr %arrayidx5, align 4, !tbaa !9
  %inc = add i32 %k.024, 1
  br label %for.inc

for.inc:                                          ; preds = %for.body, %if.then
  %k.1 = phi i32 [ %inc, %if.then ], [ %k.024, %for.body ]
  %5 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %5, i64 4
  %6 = load i32, ptr %arrayidx.1, align 4, !tbaa !9
  %cmp1.1 = icmp slt i32 %6, %pivot
  br i1 %cmp1.1, label %if.then.1, label %for.inc.1

if.then.1:                                        ; preds = %for.inc
  %idxprom4.1 = zext i32 %k.1 to i64
  %arrayidx5.1 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %idxprom4.1
  %7 = load i32, ptr %arrayidx5.1, align 4, !tbaa !9
  store i32 %7, ptr %arrayidx.1, align 4, !tbaa !9
  store i32 %6, ptr %arrayidx5.1, align 4, !tbaa !9
  %inc.1 = add i32 %k.1, 1
  br label %for.inc.1

for.inc.1:                                        ; preds = %if.then.1, %for.inc
  %k.1.1 = phi i32 [ %inc.1, %if.then.1 ], [ %k.1, %for.inc ]
  %indvars.iv.next.1 = add nuw nsw i64 %indvars.iv, 2
  %niter.next.1 = add i64 %niter, 2
  %niter.ncmp.1 = icmp eq i64 %niter.next.1, %unroll_iter
  br i1 %niter.ncmp.1, label %for.cond.cleanup.loopexit.unr-lcssa, label %for.body, !llvm.loop !10
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %a = alloca [7 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(28) %a, ptr noundef nonnull align 16 dereferenceable(28) @__const.main.a, i64 28, i1 false)
  %call = call i32 @partition(ptr noundef nonnull %a, i32 noundef 7, i32 noundef 5)
  %cmp1 = icmp ne i32 %call, 0
  %0 = load i32, ptr %a, align 16, !tbaa !9
  %1 = icmp sgt i32 %0, 4
  %cmp4 = xor i1 %cmp1, %1
  %cmp1.1 = icmp ugt i32 %call, 1
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %a, i64 4
  %2 = load i32, ptr %arrayidx.1, align 4, !tbaa !9
  %3 = icmp sgt i32 %2, 4
  %cmp4.1 = xor i1 %cmp1.1, %3
  %cmp1.2 = icmp ugt i32 %call, 2
  %arrayidx.2 = getelementptr inbounds nuw i8, ptr %a, i64 8
  %4 = load i32, ptr %arrayidx.2, align 8, !tbaa !9
  %5 = icmp sgt i32 %4, 4
  %cmp4.2 = xor i1 %cmp1.2, %5
  %arrayidx.3 = getelementptr inbounds nuw i8, ptr %a, i64 12
  %6 = insertelement <4 x i32> poison, i32 %call, i64 0
  %7 = shufflevector <4 x i32> %6, <4 x i32> poison, <4 x i32> zeroinitializer
  %8 = icmp ugt <4 x i32> %7, <i32 3, i32 4, i32 5, i32 6>
  %9 = load i32, ptr %arrayidx.3, align 4, !tbaa !9
  %10 = load <4 x i32>, ptr %arrayidx.3, align 4, !tbaa !9
  %11 = icmp sgt <4 x i32> %10, splat (i32 4)
  %12 = xor <4 x i1> %8, %11
  %13 = freeze <4 x i1> %12
  %14 = bitcast <4 x i1> %13 to i4
  %15 = icmp eq i4 %14, -1
  %cmp4.2.fr = freeze i1 %cmp4.2
  %op.rdx = and i1 %15, %cmp4.2.fr
  %16 = freeze i1 %cmp4.1
  %17 = and i1 %op.rdx, %16
  %op.rdx21 = select i1 %17, i1 %cmp4, i1 false
  %mul = select i1 %op.rdx21, i32 100, i32 0
  %mul6 = mul nsw i32 %call, 10
  %add = add nsw i32 %mul, %mul6
  %add8 = add nsw i32 %add, %9
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %add8
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #3

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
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
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
