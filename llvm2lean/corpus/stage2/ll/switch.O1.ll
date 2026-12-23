; ModuleID = 'src/switch.c'
source_filename = "src/switch.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.keys = private unnamed_addr constant [6 x i32] [i32 -100, i32 7, i32 1000, i32 65536, i32 99999, i32 3], align 16
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@switch.table.main = private unnamed_addr constant [4 x i16] [i16 11, i16 10, i16 1100, i16 1000], align 4

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  br label %for.body

for.body:                                         ; preds = %entry, %for.body
  %i.044 = phi i32 [ -1, %entry ], [ %inc, %for.body ]
  %acc.043 = phi i32 [ 0, %entry ], [ %add, %for.body ]
  %0 = icmp ult i32 %i.044, 6
  %switch.idx.mult = mul nsw i32 %i.044, 11
  %switch.offset = add nsw i32 %switch.idx.mult, 11
  %retval.0.i = select i1 %0, i32 %switch.offset, i32 -1
  %add = add nsw i32 %retval.0.i, %acc.043
  %inc = add nsw i32 %i.044, 1
  %exitcond.not = icmp eq i32 %inc, 7
  br i1 %exitcond.not, label %for.body5, label %for.body, !llvm.loop !9

for.body5:                                        ; preds = %for.body, %sparse.exit
  %indvars.iv = phi i64 [ %indvars.iv.next, %sparse.exit ], [ 0, %for.body ]
  %acc.145 = phi i32 [ %add8, %sparse.exit ], [ %add, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr @__const.main.keys, i64 %indvars.iv
  %1 = load i32, ptr %arrayidx, align 4, !tbaa !12
  switch i32 %1, label %sw.default.i39 [
    i32 -100, label %sparse.exit
    i32 7, label %sw.bb1.i38
    i32 1000, label %sw.bb2.i37
    i32 65536, label %sw.bb3.i36
    i32 99999, label %sw.bb4.i34
  ]

sw.bb1.i38:                                       ; preds = %for.body5
  br label %sparse.exit

sw.bb2.i37:                                       ; preds = %for.body5
  br label %sparse.exit

sw.bb3.i36:                                       ; preds = %for.body5
  br label %sparse.exit

sw.bb4.i34:                                       ; preds = %for.body5
  br label %sparse.exit

sw.default.i39:                                   ; preds = %for.body5
  br label %sparse.exit

sparse.exit:                                      ; preds = %for.body5, %sw.bb1.i38, %sw.bb2.i37, %sw.bb3.i36, %sw.bb4.i34, %sw.default.i39
  %retval.0.i35 = phi i32 [ 0, %sw.default.i39 ], [ 5, %sw.bb4.i34 ], [ 2, %sw.bb1.i38 ], [ 3, %sw.bb2.i37 ], [ 4, %sw.bb3.i36 ], [ 1, %for.body5 ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %2 = trunc nuw nsw i64 %indvars.iv.next to i32
  %mul = mul nuw nsw i32 %retval.0.i35, %2
  %add8 = add nsw i32 %mul, %acc.145
  %exitcond50.not = icmp eq i64 %indvars.iv.next, 6
  br i1 %exitcond50.not, label %for.body16, label %for.body5, !llvm.loop !13

for.cond.cleanup15:                               ; preds = %for.body16
  %call22 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add18)
  %and = and i32 %add18, 127
  ret i32 %and

for.body16:                                       ; preds = %sparse.exit, %for.body16
  %i12.048 = phi i32 [ %inc20, %for.body16 ], [ 0, %sparse.exit ]
  %acc.247 = phi i32 [ %add18, %for.body16 ], [ %add8, %sparse.exit ]
  %and.i = and i32 %i12.048, 3
  %3 = zext nneg i32 %and.i to i64
  %switch.gep = getelementptr inbounds nuw [2 x i8], ptr @switch.table.main, i64 %3
  %switch.load = load i16, ptr %switch.gep, align 2
  %switch.ext = zext i16 %switch.load to i32
  %add18 = add nsw i32 %acc.247, %switch.ext
  %inc20 = add nuw nsw i32 %i12.048, 1
  %exitcond51.not = icmp eq i32 %inc20, 8
  br i1 %exitcond51.not, label %for.cond.cleanup15, label %for.body16, !llvm.loop !14
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
!14 = distinct !{!14, !10, !11}
