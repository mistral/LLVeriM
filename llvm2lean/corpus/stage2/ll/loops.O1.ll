; ModuleID = 'src/loops.c'
source_filename = "src/loops.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%u %u %u %u\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  br label %for.cond10.preheader

for.cond10.preheader:                             ; preds = %entry, %cleanup
  %a.067 = phi i32 [ 0, %entry ], [ %inc25, %cleanup ]
  %nest.066 = phi i32 [ 0, %entry ], [ %nest.1.lcssa, %cleanup ]
  br label %for.body13

for.cond.cleanup8:                                ; preds = %cleanup
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 332833500, i32 noundef 1082, i32 noundef 280483, i32 noundef %nest.1.lcssa)
  %add30 = add i32 %nest.1.lcssa, 57
  %and = and i32 %add30, 127
  ret i32 %and

for.body13:                                       ; preds = %for.cond10.preheader, %for.inc21
  %b.065 = phi i32 [ %a.067, %for.cond10.preheader ], [ %inc22, %for.inc21 ]
  %nest.164 = phi i32 [ %nest.066, %for.cond10.preheader ], [ %nest.2, %for.inc21 ]
  %add14 = add nuw nsw i32 %b.065, %a.067
  %rem = urem i32 %add14, 7
  %cmp15 = icmp eq i32 %rem, 0
  br i1 %cmp15, label %for.inc21, label %if.end

if.end:                                           ; preds = %for.body13
  %cmp16 = icmp samesign ugt i32 %b.065, 17
  br i1 %cmp16, label %cleanup, label %if.end18

if.end18:                                         ; preds = %if.end
  %mul19 = mul nuw nsw i32 %b.065, %a.067
  %add20 = add i32 %mul19, %nest.164
  br label %for.inc21

for.inc21:                                        ; preds = %for.body13, %if.end18
  %nest.2 = phi i32 [ %nest.164, %for.body13 ], [ %add20, %if.end18 ]
  %inc22 = add nuw nsw i32 %b.065, 1
  %exitcond.not = icmp eq i32 %inc22, 20
  br i1 %exitcond.not, label %cleanup, label %for.body13, !llvm.loop !9

cleanup:                                          ; preds = %if.end, %for.inc21
  %nest.1.lcssa = phi i32 [ %nest.164, %if.end ], [ %nest.2, %for.inc21 ]
  %inc25 = add nuw nsw i32 %a.067, 1
  %exitcond68.not = icmp eq i32 %inc25, 20
  br i1 %exitcond68.not, label %for.cond.cleanup8, label %for.cond10.preheader, !llvm.loop !12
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
!12 = distinct !{!12, !10, !11}
