; ModuleID = 'src/goto_sm.c'
source_filename = "src/goto_sm.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str.1 = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  br label %if.end.lr.ph

if.end.lr.ph:                                     ; preds = %entry, %if.then32
  %i.0.ph81 = phi i32 [ 0, %entry ], [ %inc26, %if.then32 ]
  %transitions.0.ph80 = phi i32 [ 0, %entry ], [ %inc33, %if.then32 ]
  br label %if.end

s0:                                               ; preds = %if.end
  br i1 %tobool.not, label %done, label %if.end

if.end:                                           ; preds = %if.end.lr.ph, %s0
  %i.070 = phi i32 [ %i.0.ph81, %if.end.lr.ph ], [ %inc, %s0 ]
  %inc = add nsw i32 %i.070, 1
  %idxprom51 = zext nneg i32 %i.070 to i64
  %0 = shl nuw i64 1, %idxprom51
  %1 = and i64 %0, 67
  %cmp.not = icmp eq i64 %1, 0
  %tobool.not = icmp eq i32 %inc, 10
  br i1 %cmp.not, label %s0, label %s1.preheader

s1.preheader:                                     ; preds = %if.end
  br i1 %tobool.not, label %done.loopexit54, label %if.end11

s1:                                               ; preds = %if.end11
  br i1 %tobool9.not, label %done.loopexit54, label %if.end11

if.end11:                                         ; preds = %s1.preheader, %s1
  %i.173 = phi i32 [ %inc12, %s1 ], [ %inc, %s1.preheader ]
  %inc12 = add nsw i32 %i.173, 1
  %idxprom752 = zext nneg i32 %i.173 to i64
  %2 = shl nuw i64 1, %idxprom752
  %3 = and i64 %2, 156
  %cmp16.not = icmp eq i64 %3, 0
  %tobool9.not = icmp eq i32 %inc12, 10
  br i1 %cmp16.not, label %s1, label %s2.preheader

s2.preheader:                                     ; preds = %if.end11
  br i1 %tobool9.not, label %done.loopexit, label %if.end25

s2:                                               ; preds = %if.end25
  %tobool23.not = icmp eq i32 %inc26, 10
  br i1 %tobool23.not, label %done.loopexit, label %if.end25

if.end25:                                         ; preds = %s2.preheader, %s2
  %i.277 = phi i32 [ %inc26, %s2 ], [ %inc12, %s2.preheader ]
  %inc26 = add nsw i32 %i.277, 1
  %idxprom2153 = zext nneg i32 %i.277 to i64
  %4 = shl nuw i64 1, %idxprom2153
  %5 = and i64 %4, 800
  %cmp30.not = icmp eq i64 %5, 0
  br i1 %cmp30.not, label %s2, label %if.then32

if.then32:                                        ; preds = %if.end25
  %inc33 = add nuw nsw i32 %transitions.0.ph80, 3
  %tobool.not69 = icmp eq i32 %inc26, 10
  br i1 %tobool.not69, label %done, label %if.end.lr.ph

done.loopexit:                                    ; preds = %s2.preheader, %s2
  %inc19.le = add nuw nsw i32 %transitions.0.ph80, 2
  br label %done

done.loopexit54:                                  ; preds = %s1.preheader, %s1
  %inc5.le = add nuw nsw i32 %transitions.0.ph80, 1
  br label %done

done:                                             ; preds = %if.then32, %s0, %done.loopexit54, %done.loopexit
  %state.1 = phi i32 [ 1, %done.loopexit54 ], [ 2, %done.loopexit ], [ 0, %s0 ], [ 0, %if.then32 ]
  %transitions.1 = phi i32 [ %inc5.le, %done.loopexit54 ], [ %inc19.le, %done.loopexit ], [ %transitions.0.ph80, %s0 ], [ %inc33, %if.then32 ]
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %state.1, i32 noundef %transitions.1)
  ret i32 %transitions.1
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
