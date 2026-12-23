; ModuleID = 'src/globals.c'
source_filename = "src/globals.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [6 x i8] c"alpha\00", align 1
@.str.1 = private unnamed_addr constant [5 x i8] c"beta\00", align 1
@cfgs = dso_local local_unnamed_addr global [2 x { ptr, [3 x i32], [4 x i8] }] [{ ptr, [3 x i32], [4 x i8] } { ptr @.str, [3 x i32] [i32 1, i32 2, i32 3], [4 x i8] zeroinitializer }, { ptr, [3 x i32], [4 x i8] } { ptr @.str.1, [3 x i32] [i32 4, i32 5, i32 0], [4 x i8] zeroinitializer }], align 16
@counter = dso_local global i32 0, align 4
@gp = dso_local local_unnamed_addr global ptr @counter, align 8
@table = internal unnamed_addr constant [8 x i32] [i32 1, i32 1, i32 2, i32 6, i32 24, i32 120, i32 720, i32 5040], align 16
@.str.2 = private unnamed_addr constant [19 x i8] c"%d %d %d %d %s %d\0A\00", align 1
@next_id.id = internal unnamed_addr global i32 100, align 4

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %counter.promoted = load i32, ptr @counter, align 4, !tbaa !9
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  store i32 %add, ptr @counter, align 4, !tbaa !9
  %0 = load i32, ptr @next_id.id, align 4, !tbaa !9
  %inc.i = add nsw i32 %0, 1
  %inc.i7 = add nsw i32 %0, 2
  %inc.i8 = add nsw i32 %0, 3
  store i32 %inc.i8, ptr @next_id.id, align 4, !tbaa !9
  %1 = load ptr, ptr @gp, align 8, !tbaa !10
  %2 = load i32, ptr %1, align 4, !tbaa !9
  %add3 = add nsw i32 %2, 1
  store i32 %add3, ptr %1, align 4, !tbaa !9
  %3 = load i32, ptr @counter, align 4, !tbaa !9
  %4 = load ptr, ptr getelementptr inbounds nuw (i8, ptr @cfgs, i64 24), align 8, !tbaa !13
  %5 = load i32, ptr getelementptr inbounds nuw (i8, ptr @cfgs, i64 40), align 8, !tbaa !9
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %3, i32 noundef %0, i32 noundef %inc.i, i32 noundef %inc.i7, ptr noundef %4, i32 noundef %5)
  %6 = load i32, ptr @counter, align 4, !tbaa !9
  %and = and i32 %6, 127
  ret i32 %and

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %add910 = phi i32 [ %counter.promoted, %entry ], [ %add, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr @table, i64 %indvars.iv
  %7 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %add = add nsw i32 %add910, %7
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 8
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !16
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
!9 = !{!6, !6, i64 0}
!10 = !{!11, !11, i64 0}
!11 = !{!"p1 int", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!14, !15, i64 0}
!14 = !{!"Cfg", !15, i64 0, !7, i64 8}
!15 = !{!"p1 omnipotent char", !12, i64 0}
!16 = distinct !{!16, !17, !18}
!17 = !{!"llvm.loop.mustprogress"}
!18 = !{!"llvm.loop.unroll.disable"}
