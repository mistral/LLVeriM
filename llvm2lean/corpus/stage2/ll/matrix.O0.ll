; ModuleID = 'll/matrix.O0raw.ll'
source_filename = "src/matrix.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@A = internal global [8 x [8 x i32]] zeroinitializer, align 16
@B = internal global [8 x [8 x i32]] zeroinitializer, align 16
@C = internal global [8 x [8 x i32]] zeroinitializer, align 16
@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc12, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc13, %for.inc12 ]
  %cmp = icmp slt i32 %i.0, 8
  br i1 %cmp, label %for.body, label %for.end14

for.body:                                         ; preds = %for.cond
  br label %for.cond1

for.cond1:                                        ; preds = %for.inc, %for.body
  %j.0 = phi i32 [ 0, %for.body ], [ %inc, %for.inc ]
  %cmp2 = icmp slt i32 %j.0, 8
  br i1 %cmp2, label %for.body3, label %for.end

for.body3:                                        ; preds = %for.cond1
  %mul = mul nsw i32 2, %j.0
  %add = add nsw i32 %i.0, %mul
  %sub = sub nsw i32 %add, 5
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [8 x [8 x i32]], ptr @A, i64 0, i64 %idxprom
  %idxprom4 = sext i32 %j.0 to i64
  %arrayidx5 = getelementptr inbounds [8 x i32], ptr %arrayidx, i64 0, i64 %idxprom4
  store i32 %sub, ptr %arrayidx5, align 4
  %mul6 = mul nsw i32 %i.0, %j.0
  %rem = srem i32 %mul6, 7
  %sub7 = sub nsw i32 %rem, 3
  %idxprom8 = sext i32 %i.0 to i64
  %arrayidx9 = getelementptr inbounds [8 x [8 x i32]], ptr @B, i64 0, i64 %idxprom8
  %idxprom10 = sext i32 %j.0 to i64
  %arrayidx11 = getelementptr inbounds [8 x i32], ptr %arrayidx9, i64 0, i64 %idxprom10
  store i32 %sub7, ptr %arrayidx11, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body3
  %inc = add nsw i32 %j.0, 1
  br label %for.cond1, !llvm.loop !5

for.end:                                          ; preds = %for.cond1
  br label %for.inc12

for.inc12:                                        ; preds = %for.end
  %inc13 = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end14:                                        ; preds = %for.cond
  br label %for.cond16

for.cond16:                                       ; preds = %for.inc46, %for.end14
  %i15.0 = phi i32 [ 0, %for.end14 ], [ %inc47, %for.inc46 ]
  %cmp17 = icmp slt i32 %i15.0, 8
  br i1 %cmp17, label %for.body18, label %for.end48

for.body18:                                       ; preds = %for.cond16
  br label %for.cond20

for.cond20:                                       ; preds = %for.inc43, %for.body18
  %j19.0 = phi i32 [ 0, %for.body18 ], [ %inc44, %for.inc43 ]
  %cmp21 = icmp slt i32 %j19.0, 8
  br i1 %cmp21, label %for.body22, label %for.end45

for.body22:                                       ; preds = %for.cond20
  br label %for.cond23

for.cond23:                                       ; preds = %for.inc36, %for.body22
  %k.0 = phi i32 [ 0, %for.body22 ], [ %inc37, %for.inc36 ]
  %s.0 = phi i32 [ 0, %for.body22 ], [ %add35, %for.inc36 ]
  %cmp24 = icmp slt i32 %k.0, 8
  br i1 %cmp24, label %for.body25, label %for.end38

for.body25:                                       ; preds = %for.cond23
  %idxprom26 = sext i32 %i15.0 to i64
  %arrayidx27 = getelementptr inbounds [8 x [8 x i32]], ptr @A, i64 0, i64 %idxprom26
  %idxprom28 = sext i32 %k.0 to i64
  %arrayidx29 = getelementptr inbounds [8 x i32], ptr %arrayidx27, i64 0, i64 %idxprom28
  %0 = load i32, ptr %arrayidx29, align 4
  %idxprom30 = sext i32 %k.0 to i64
  %arrayidx31 = getelementptr inbounds [8 x [8 x i32]], ptr @B, i64 0, i64 %idxprom30
  %idxprom32 = sext i32 %j19.0 to i64
  %arrayidx33 = getelementptr inbounds [8 x i32], ptr %arrayidx31, i64 0, i64 %idxprom32
  %1 = load i32, ptr %arrayidx33, align 4
  %mul34 = mul nsw i32 %0, %1
  %add35 = add nsw i32 %s.0, %mul34
  br label %for.inc36

for.inc36:                                        ; preds = %for.body25
  %inc37 = add nsw i32 %k.0, 1
  br label %for.cond23, !llvm.loop !8

for.end38:                                        ; preds = %for.cond23
  %idxprom39 = sext i32 %i15.0 to i64
  %arrayidx40 = getelementptr inbounds [8 x [8 x i32]], ptr @C, i64 0, i64 %idxprom39
  %idxprom41 = sext i32 %j19.0 to i64
  %arrayidx42 = getelementptr inbounds [8 x i32], ptr %arrayidx40, i64 0, i64 %idxprom41
  store i32 %s.0, ptr %arrayidx42, align 4
  br label %for.inc43

for.inc43:                                        ; preds = %for.end38
  %inc44 = add nsw i32 %j19.0, 1
  br label %for.cond20, !llvm.loop !9

for.end45:                                        ; preds = %for.cond20
  br label %for.inc46

for.inc46:                                        ; preds = %for.end45
  %inc47 = add nsw i32 %i15.0, 1
  br label %for.cond16, !llvm.loop !10

for.end48:                                        ; preds = %for.cond16
  br label %for.cond50

for.cond50:                                       ; preds = %for.inc58, %for.end48
  %tr.0 = phi i32 [ 0, %for.end48 ], [ %add57, %for.inc58 ]
  %i49.0 = phi i32 [ 0, %for.end48 ], [ %inc59, %for.inc58 ]
  %cmp51 = icmp slt i32 %i49.0, 8
  br i1 %cmp51, label %for.body52, label %for.end60

for.body52:                                       ; preds = %for.cond50
  %idxprom53 = sext i32 %i49.0 to i64
  %arrayidx54 = getelementptr inbounds [8 x [8 x i32]], ptr @C, i64 0, i64 %idxprom53
  %idxprom55 = sext i32 %i49.0 to i64
  %arrayidx56 = getelementptr inbounds [8 x i32], ptr %arrayidx54, i64 0, i64 %idxprom55
  %2 = load i32, ptr %arrayidx56, align 4
  %add57 = add nsw i32 %tr.0, %2
  br label %for.inc58

for.inc58:                                        ; preds = %for.body52
  %inc59 = add nsw i32 %i49.0, 1
  br label %for.cond50, !llvm.loop !11

for.end60:                                        ; preds = %for.cond50
  %3 = load i32, ptr @C, align 16
  %4 = load i32, ptr getelementptr inbounds nuw (i8, ptr @C, i64 252), align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %3, i32 noundef %4, i32 noundef %tr.0)
  %and = and i32 %tr.0, 127
  ret i32 %and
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
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
!10 = distinct !{!10, !6}
!11 = distinct !{!11, !6}
