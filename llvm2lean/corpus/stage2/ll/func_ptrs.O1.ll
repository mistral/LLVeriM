; ModuleID = 'src/func_ptrs.c'
source_filename = "src/func_ptrs.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.ops = private unnamed_addr constant [3 x ptr] [ptr @add, ptr @sub, ptr @mul], align 16
@__const.main.xs = private unnamed_addr constant [5 x i32] [i32 3, i32 1, i32 4, i32 1, i32 5], align 16
@.str = private unnamed_addr constant [27 x i8] c"%d %d %d | %d %d %d %d %d\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %xs = alloca [5 x i32], align 16
  %r = alloca [3 x i32], align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %xs) #4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(20) %xs, ptr noundef nonnull align 16 dereferenceable(20) @__const.main.xs, i64 20, i1 false)
  call void @llvm.lifetime.start.p0(ptr nonnull %r) #4
  br label %for.body

for.cond.loopexit.i:                              ; preds = %for.inc.i, %for.body.i
  %indvars.iv.next.i = add nuw nsw i64 %indvars.iv.i, 1
  %exitcond44.not.i = icmp eq i64 %indvars.iv.next42.i, 5
  br i1 %exitcond44.not.i, label %sort_with.exit, label %for.body.i, !llvm.loop !9

for.body.i:                                       ; preds = %fold.exit, %for.cond.loopexit.i
  %indvars.iv41.i = phi i64 [ %indvars.iv.next42.i, %for.cond.loopexit.i ], [ 0, %fold.exit ]
  %indvars.iv.i = phi i64 [ %indvars.iv.next.i, %for.cond.loopexit.i ], [ 1, %fold.exit ]
  %indvars.iv.next42.i = add nuw nsw i64 %indvars.iv41.i, 1
  %cmp335.i = icmp samesign ult i64 %indvars.iv41.i, 4
  br i1 %cmp335.i, label %for.body5.lr.ph.i, label %for.cond.loopexit.i

for.body5.lr.ph.i:                                ; preds = %for.body.i
  %arrayidx.i = getelementptr inbounds nuw [4 x i8], ptr %xs, i64 %indvars.iv41.i
  br label %for.body5.i

for.body5.i:                                      ; preds = %for.inc.i, %for.body5.lr.ph.i
  %indvars.iv38.i = phi i64 [ %indvars.iv.i, %for.body5.lr.ph.i ], [ %indvars.iv.next39.i, %for.inc.i ]
  %arrayidx7.i = getelementptr inbounds nuw [4 x i8], ptr %xs, i64 %indvars.iv38.i
  %0 = load i32, ptr %arrayidx7.i, align 4, !tbaa !12
  %1 = load i32, ptr %arrayidx.i, align 4, !tbaa !12
  %cmp8.i = icmp sgt i32 %0, %1
  br i1 %cmp8.i, label %if.then.i, label %for.inc.i

if.then.i:                                        ; preds = %for.body5.i
  store i32 %0, ptr %arrayidx.i, align 4, !tbaa !12
  store i32 %1, ptr %arrayidx7.i, align 4, !tbaa !12
  br label %for.inc.i

for.inc.i:                                        ; preds = %if.then.i, %for.body5.i
  %indvars.iv.next39.i = add nuw nsw i64 %indvars.iv38.i, 1
  %exitcond.not.i = icmp eq i64 %indvars.iv.next39.i, 5
  br i1 %exitcond.not.i, label %for.cond.loopexit.i, label %for.body5.i, !llvm.loop !13

sort_with.exit:                                   ; preds = %for.cond.loopexit.i
  %2 = load i32, ptr %r, align 4, !tbaa !12
  %arrayidx5 = getelementptr inbounds nuw i8, ptr %r, i64 4
  %3 = load i32, ptr %arrayidx5, align 4, !tbaa !12
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %r, i64 8
  %4 = load i32, ptr %arrayidx6, align 4, !tbaa !12
  %5 = load i32, ptr %xs, align 16, !tbaa !12
  %arrayidx8 = getelementptr inbounds nuw i8, ptr %xs, i64 4
  %6 = load i32, ptr %arrayidx8, align 4, !tbaa !12
  %arrayidx9 = getelementptr inbounds nuw i8, ptr %xs, i64 8
  %7 = load i32, ptr %arrayidx9, align 8, !tbaa !12
  %arrayidx10 = getelementptr inbounds nuw i8, ptr %xs, i64 12
  %8 = load i32, ptr %arrayidx10, align 4, !tbaa !12
  %arrayidx11 = getelementptr inbounds nuw i8, ptr %xs, i64 16
  %9 = load i32, ptr %arrayidx11, align 16, !tbaa !12
  %call12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %2, i32 noundef %3, i32 noundef %4, i32 noundef %5, i32 noundef %6, i32 noundef %7, i32 noundef %8, i32 noundef %9)
  %add15 = add nsw i32 %3, %2
  %add17 = add nsw i32 %add15, %4
  %and = and i32 %add17, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %r) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %xs) #4
  ret i32 %and

for.body:                                         ; preds = %entry, %fold.exit
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %fold.exit ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr @__const.main.ops, i64 %indvars.iv
  %10 = load ptr, ptr %arrayidx, align 8, !tbaa !14
  %11 = trunc nuw nsw i64 %indvars.iv.next to i32
  br label %for.body.i22

for.body.i22:                                     ; preds = %for.body.i22, %for.body
  %indvars.iv.i23 = phi i64 [ 0, %for.body ], [ %indvars.iv.next.i25, %for.body.i22 ]
  %init.addr.04.i = phi i32 [ %11, %for.body ], [ %call.i, %for.body.i22 ]
  %arrayidx.i24 = getelementptr inbounds nuw [4 x i8], ptr %xs, i64 %indvars.iv.i23
  %12 = load i32, ptr %arrayidx.i24, align 4, !tbaa !12
  %call.i = tail call i32 %10(i32 noundef %init.addr.04.i, i32 noundef %12) #4, !inline_history !16
  %indvars.iv.next.i25 = add nuw nsw i64 %indvars.iv.i23, 1
  %exitcond.not.i26 = icmp eq i64 %indvars.iv.next.i25, 5
  br i1 %exitcond.not.i26, label %fold.exit, label %for.body.i22, !llvm.loop !17

fold.exit:                                        ; preds = %for.body.i22
  %arrayidx2 = getelementptr inbounds nuw [4 x i8], ptr %r, i64 %indvars.iv
  store i32 %call.i, ptr %arrayidx2, align 4, !tbaa !12
  %exitcond.not = icmp eq i64 %indvars.iv.next, 3
  br i1 %exitcond.not, label %for.body.i, label %for.body, !llvm.loop !18
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define internal i32 @add(i32 noundef %a, i32 noundef %b) #2 {
entry:
  %add = add nsw i32 %b, %a
  ret i32 %add
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define internal i32 @sub(i32 noundef %a, i32 noundef %b) #2 {
entry:
  %sub = sub nsw i32 %a, %b
  ret i32 %sub
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define internal i32 @mul(i32 noundef %a, i32 noundef %b) #2 {
entry:
  %mul = mul nsw i32 %b, %a
  ret i32 %mul
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = !{!6, !6, i64 0}
!13 = distinct !{!13, !10, !11}
!14 = !{!15, !15, i64 0}
!15 = !{!"any pointer", !7, i64 0}
!16 = distinct !{null}
!17 = distinct !{!17, !10, !11}
!18 = distinct !{!18, !10, !11}
