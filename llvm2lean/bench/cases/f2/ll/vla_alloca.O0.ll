; ModuleID = 'll/vla_alloca.O0raw.ll'
source_filename = "src/vla_alloca.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @tri(i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc16, %entry
  %k.0 = phi i32 [ 1, %entry ], [ %inc17, %for.inc16 ]
  %s.0 = phi i32 [ 0, %entry ], [ %s.1, %for.inc16 ]
  %cmp = icmp sle i32 %k.0, %n
  br i1 %cmp, label %for.body, label %for.end18

for.body:                                         ; preds = %for.cond
  %conv = sext i32 %k.0 to i64
  %mul = mul i64 %conv, 4
  %0 = alloca i8, i64 %mul, align 16
  br label %for.cond1

for.cond1:                                        ; preds = %for.inc, %for.body
  %i.0 = phi i32 [ 0, %for.body ], [ %inc, %for.inc ]
  %cmp2 = icmp slt i32 %i.0, %k.0
  br i1 %cmp2, label %for.body4, label %for.end

for.body4:                                        ; preds = %for.cond1
  %add = add nsw i32 %i.0, 1
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %0, i64 %idxprom
  store i32 %add, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body4
  %inc = add nsw i32 %i.0, 1
  br label %for.cond1, !llvm.loop !5

for.end:                                          ; preds = %for.cond1
  br label %for.cond6

for.cond6:                                        ; preds = %for.inc13, %for.end
  %s.1 = phi i32 [ %s.0, %for.end ], [ %add12, %for.inc13 ]
  %i5.0 = phi i32 [ 0, %for.end ], [ %inc14, %for.inc13 ]
  %cmp7 = icmp slt i32 %i5.0, %k.0
  br i1 %cmp7, label %for.body9, label %for.end15

for.body9:                                        ; preds = %for.cond6
  %idxprom10 = sext i32 %i5.0 to i64
  %arrayidx11 = getelementptr inbounds i32, ptr %0, i64 %idxprom10
  %1 = load i32, ptr %arrayidx11, align 4
  %add12 = add nsw i32 %s.1, %1
  br label %for.inc13

for.inc13:                                        ; preds = %for.body9
  %inc14 = add nsw i32 %i5.0, 1
  br label %for.cond6, !llvm.loop !7

for.end15:                                        ; preds = %for.cond6
  br label %for.inc16

for.inc16:                                        ; preds = %for.end15
  %inc17 = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !8

for.end18:                                        ; preds = %for.cond
  ret i32 %s.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @tri(i32 noundef 6)
  ret i32 %call
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
