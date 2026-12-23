; ModuleID = 'll/goto_sm.O0raw.ll'
source_filename = "src/goto_sm.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [11 x i8] c"aabbbcabcc\00", align 1
@.str.1 = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  br label %s0

s0:                                               ; preds = %if.then32, %if.end6, %entry
  %transitions.0 = phi i32 [ 0, %entry ], [ %inc33, %if.then32 ], [ %transitions.0, %if.end6 ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc26, %if.then32 ], [ %inc, %if.end6 ]
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i8, ptr @.str, i64 %idxprom
  %0 = load i8, ptr %arrayidx, align 1
  %tobool = icmp ne i8 %0, 0
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %s0
  br label %done

if.end:                                           ; preds = %s0
  %inc = add nsw i32 %i.0, 1
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds i8, ptr @.str, i64 %idxprom1
  %1 = load i8, ptr %arrayidx2, align 1
  %conv = sext i8 %1 to i32
  %cmp = icmp eq i32 %conv, 97
  br i1 %cmp, label %if.then4, label %if.end6

if.then4:                                         ; preds = %if.end
  %inc5 = add nsw i32 %transitions.0, 1
  br label %s1

if.end6:                                          ; preds = %if.end
  br label %s0

s1:                                               ; preds = %if.end20, %if.then4
  %i.1 = phi i32 [ %inc, %if.then4 ], [ %inc12, %if.end20 ]
  %idxprom7 = sext i32 %i.1 to i64
  %arrayidx8 = getelementptr inbounds i8, ptr @.str, i64 %idxprom7
  %2 = load i8, ptr %arrayidx8, align 1
  %tobool9 = icmp ne i8 %2, 0
  br i1 %tobool9, label %if.end11, label %if.then10

if.then10:                                        ; preds = %s1
  br label %done

if.end11:                                         ; preds = %s1
  %inc12 = add nsw i32 %i.1, 1
  %idxprom13 = sext i32 %i.1 to i64
  %arrayidx14 = getelementptr inbounds i8, ptr @.str, i64 %idxprom13
  %3 = load i8, ptr %arrayidx14, align 1
  %conv15 = sext i8 %3 to i32
  %cmp16 = icmp eq i32 %conv15, 98
  br i1 %cmp16, label %if.then18, label %if.end20

if.then18:                                        ; preds = %if.end11
  %inc19 = add nsw i32 %inc5, 1
  br label %s2

if.end20:                                         ; preds = %if.end11
  br label %s1

s2:                                               ; preds = %if.end34, %if.then18
  %i.2 = phi i32 [ %inc12, %if.then18 ], [ %inc26, %if.end34 ]
  %idxprom21 = sext i32 %i.2 to i64
  %arrayidx22 = getelementptr inbounds i8, ptr @.str, i64 %idxprom21
  %4 = load i8, ptr %arrayidx22, align 1
  %tobool23 = icmp ne i8 %4, 0
  br i1 %tobool23, label %if.end25, label %if.then24

if.then24:                                        ; preds = %s2
  br label %done

if.end25:                                         ; preds = %s2
  %inc26 = add nsw i32 %i.2, 1
  %idxprom27 = sext i32 %i.2 to i64
  %arrayidx28 = getelementptr inbounds i8, ptr @.str, i64 %idxprom27
  %5 = load i8, ptr %arrayidx28, align 1
  %conv29 = sext i8 %5 to i32
  %cmp30 = icmp eq i32 %conv29, 99
  br i1 %cmp30, label %if.then32, label %if.end34

if.then32:                                        ; preds = %if.end25
  %inc33 = add nsw i32 %inc19, 1
  br label %s0

if.end34:                                         ; preds = %if.end25
  br label %s2

done:                                             ; preds = %if.then24, %if.then10, %if.then
  %state.1 = phi i32 [ 2, %if.then24 ], [ 1, %if.then10 ], [ 0, %if.then ]
  %transitions.1 = phi i32 [ %inc19, %if.then24 ], [ %inc5, %if.then10 ], [ %transitions.0, %if.then ]
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %state.1, i32 noundef %transitions.1)
  ret i32 %transitions.1
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
