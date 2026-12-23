; ModuleID = 'src/sort_search.c'
source_filename = "src/sort_search.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@.str.1 = private unnamed_addr constant [8 x i8] c"\0A%d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca [32 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #3
  br label %for.body

for.body.i:                                       ; preds = %for.body, %while.end.i
  %indvars.iv.i = phi i64 [ %indvars.iv.next.i, %while.end.i ], [ 1, %for.body ]
  %arrayidx.i = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv.i
  %0 = load i32, ptr %arrayidx.i, align 4, !tbaa !9
  br label %land.rhs.i

land.rhs.i:                                       ; preds = %while.body.i, %for.body.i
  %indvars.iv29.i = phi i64 [ %indvars.iv.i, %for.body.i ], [ %indvars.iv.next30.i, %while.body.i ]
  %indvars.iv.next30.i = add nsw i64 %indvars.iv29.i, -1
  %arrayidx3.i = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv.next30.i
  %1 = load i32, ptr %arrayidx3.i, align 4, !tbaa !9
  %cmp4.i = icmp sgt i32 %1, %0
  br i1 %cmp4.i, label %while.body.i, label %while.end.i

while.body.i:                                     ; preds = %land.rhs.i
  %arrayidx8.i = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv29.i
  store i32 %1, ptr %arrayidx8.i, align 4, !tbaa !9
  %cmp1.i = icmp sgt i64 %indvars.iv29.i, 1
  br i1 %cmp1.i, label %land.rhs.i, label %while.end.i, !llvm.loop !10

while.end.i:                                      ; preds = %while.body.i, %land.rhs.i
  %j.0.in.lcssa.i = phi i64 [ 0, %while.body.i ], [ %indvars.iv29.i, %land.rhs.i ]
  %arrayidx11.i = getelementptr inbounds [4 x i8], ptr %a, i64 %j.0.in.lcssa.i
  store i32 %0, ptr %arrayidx11.i, align 4, !tbaa !9
  %indvars.iv.next.i = add nuw nsw i64 %indvars.iv.i, 1
  %exitcond.not.i = icmp eq i64 %indvars.iv.next.i, 32
  br i1 %exitcond.not.i, label %for.body5, label %for.body.i, !llvm.loop !13

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %seed.049 = phi i32 [ 12345, %entry ], [ %add, %for.body ]
  %mul = mul i32 %seed.049, 1103515245
  %add = add i32 %mul, 12345
  %shr = lshr i32 %add, 16
  %rem = urem i32 %shr, 1000
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  store i32 %rem, ptr %arrayidx, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 32
  br i1 %exitcond.not, label %for.body.i, label %for.body, !llvm.loop !14

for.cond.cleanup4:                                ; preds = %for.body5
  %arrayidx12 = getelementptr inbounds nuw i8, ptr %a, i64 68
  %2 = load i32, ptr %arrayidx12, align 4, !tbaa !9
  br label %while.body.i23

while.body.i23:                                   ; preds = %while.body.i23, %for.cond.cleanup4
  %lo.020.i = phi i32 [ 0, %for.cond.cleanup4 ], [ %lo.1.i, %while.body.i23 ]
  %hi.019.i = phi i32 [ 32, %for.cond.cleanup4 ], [ %hi.1.i, %while.body.i23 ]
  %sub.i = sub nsw i32 %hi.019.i, %lo.020.i
  %div18.i = lshr i32 %sub.i, 1
  %add.i = add nsw i32 %div18.i, %lo.020.i
  %idxprom.i = sext i32 %add.i to i64
  %arrayidx.i24 = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom.i
  %3 = load i32, ptr %arrayidx.i24, align 4, !tbaa !9
  %cmp1.i25 = icmp slt i32 %3, %2
  %add2.i = add nsw i32 %add.i, 1
  %hi.1.i = select i1 %cmp1.i25, i32 %hi.019.i, i32 %add.i
  %lo.1.i = select i1 %cmp1.i25, i32 %add2.i, i32 %lo.020.i
  %cmp.i = icmp slt i32 %lo.1.i, %hi.1.i
  br i1 %cmp.i, label %while.body.i23, label %while.end.i26, !llvm.loop !15

while.end.i26:                                    ; preds = %while.body.i23
  %cmp3.i = icmp slt i32 %lo.1.i, 32
  br i1 %cmp3.i, label %land.lhs.true.i, label %bsearch_i.exit

land.lhs.true.i:                                  ; preds = %while.end.i26
  %idxprom4.i = sext i32 %lo.1.i to i64
  %arrayidx5.i = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom4.i
  %4 = load i32, ptr %arrayidx5.i, align 4, !tbaa !9
  %cmp6.i = icmp eq i32 %4, %2
  %spec.select.i = select i1 %cmp6.i, i32 %lo.1.i, i32 -1
  br label %bsearch_i.exit

bsearch_i.exit:                                   ; preds = %while.end.i26, %land.lhs.true.i
  %cond.i = phi i32 [ -1, %while.end.i26 ], [ %spec.select.i, %land.lhs.true.i ]
  br label %while.body.i27

while.body.i27:                                   ; preds = %while.body.i27, %bsearch_i.exit
  %lo.020.i28 = phi i32 [ 0, %bsearch_i.exit ], [ %lo.1.i38, %while.body.i27 ]
  %hi.019.i29 = phi i32 [ 32, %bsearch_i.exit ], [ %hi.1.i37, %while.body.i27 ]
  %sub.i30 = sub nsw i32 %hi.019.i29, %lo.020.i28
  %div18.i31 = lshr i32 %sub.i30, 1
  %add.i32 = add nsw i32 %div18.i31, %lo.020.i28
  %idxprom.i33 = sext i32 %add.i32 to i64
  %arrayidx.i34 = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom.i33
  %5 = load i32, ptr %arrayidx.i34, align 4, !tbaa !9
  %cmp1.i35 = icmp slt i32 %5, 1001
  %add2.i36 = add nsw i32 %add.i32, 1
  %hi.1.i37 = select i1 %cmp1.i35, i32 %hi.019.i29, i32 %add.i32
  %lo.1.i38 = select i1 %cmp1.i35, i32 %add2.i36, i32 %lo.020.i28
  %cmp.i39 = icmp slt i32 %lo.1.i38, %hi.1.i37
  br i1 %cmp.i39, label %while.body.i27, label %while.end.i40, !llvm.loop !15

while.end.i40:                                    ; preds = %while.body.i27
  %cmp3.i41 = icmp slt i32 %lo.1.i38, 32
  br i1 %cmp3.i41, label %land.lhs.true.i43, label %bsearch_i.exit48

land.lhs.true.i43:                                ; preds = %while.end.i40
  %idxprom4.i44 = sext i32 %lo.1.i38 to i64
  %arrayidx5.i45 = getelementptr inbounds [4 x i8], ptr %a, i64 %idxprom4.i44
  %6 = load i32, ptr %arrayidx5.i45, align 4, !tbaa !9
  %cmp6.i46 = icmp eq i32 %6, 1001
  %spec.select.i47 = select i1 %cmp6.i46, i32 %lo.1.i38, i32 -1
  br label %bsearch_i.exit48

bsearch_i.exit48:                                 ; preds = %while.end.i40, %land.lhs.true.i43
  %cond.i42 = phi i32 [ -1, %while.end.i40 ], [ %spec.select.i47, %land.lhs.true.i43 ]
  %call16 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %cond.i, i32 noundef %cond.i42)
  %arrayidx17 = getelementptr inbounds nuw i8, ptr %a, i64 124
  %7 = load i32, ptr %arrayidx17, align 4, !tbaa !9
  %and = and i32 %7, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #3
  ret i32 %and

for.body5:                                        ; preds = %while.end.i, %for.body5
  %indvars.iv53 = phi i64 [ %indvars.iv.next54, %for.body5 ], [ 0, %while.end.i ]
  %arrayidx7 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv53
  %8 = load i32, ptr %arrayidx7, align 16, !tbaa !9
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %8)
  %indvars.iv.next54 = add nuw nsw i64 %indvars.iv53, 8
  %cmp3 = icmp samesign ult i64 %indvars.iv53, 24
  br i1 %cmp3, label %for.body5, label %for.cond.cleanup4, !llvm.loop !16
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!15 = distinct !{!15, !11, !12}
!16 = distinct !{!16, !11, !12}
