; ModuleID = 'll/sort_search.O0raw.ll'
source_filename = "src/sort_search.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@.str.1 = private unnamed_addr constant [8 x i8] c"\0A%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [32 x i32], align 16
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %seed.0 = phi i32 [ 12345, %entry ], [ %add, %for.inc ]
  %cmp = icmp slt i32 %i.0, 32
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul i32 %seed.0, 1103515245
  %add = add i32 %mul, 12345
  %shr = lshr i32 %add, 16
  %rem = urem i32 %shr, 1000
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 %idxprom
  store i32 %rem, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arraydecay = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 0
  call void @isort(ptr noundef %arraydecay, i32 noundef 32)
  br label %for.cond2

for.cond2:                                        ; preds = %for.inc7, %for.end
  %i1.0 = phi i32 [ 0, %for.end ], [ %add8, %for.inc7 ]
  %cmp3 = icmp slt i32 %i1.0, 32
  br i1 %cmp3, label %for.body4, label %for.end9

for.body4:                                        ; preds = %for.cond2
  %idxprom5 = sext i32 %i1.0 to i64
  %arrayidx6 = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 %idxprom5
  %0 = load i32, ptr %arrayidx6, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0)
  br label %for.inc7

for.inc7:                                         ; preds = %for.body4
  %add8 = add nsw i32 %i1.0, 8
  br label %for.cond2, !llvm.loop !7

for.end9:                                         ; preds = %for.cond2
  %arraydecay10 = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 0
  %arrayidx11 = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 17
  %1 = load i32, ptr %arrayidx11, align 4
  %call12 = call i32 @bsearch_i(ptr noundef %arraydecay10, i32 noundef 32, i32 noundef %1)
  %arraydecay13 = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 0
  %call14 = call i32 @bsearch_i(ptr noundef %arraydecay13, i32 noundef 32, i32 noundef 1001)
  %call15 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %call12, i32 noundef %call14)
  %arrayidx16 = getelementptr inbounds [32 x i32], ptr %a, i64 0, i64 31
  %2 = load i32, ptr %arrayidx16, align 4
  %and = and i32 %2, 127
  ret i32 %and
}

; Function Attrs: noinline nounwind uwtable
define internal void @isort(ptr noundef %a, i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %sub = sub nsw i32 %i.0, 1
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %j.0 = phi i32 [ %sub, %for.body ], [ %dec, %while.body ]
  %cmp1 = icmp sge i32 %j.0, 0
  br i1 %cmp1, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %idxprom2 = sext i32 %j.0 to i64
  %arrayidx3 = getelementptr inbounds i32, ptr %a, i64 %idxprom2
  %1 = load i32, ptr %arrayidx3, align 4
  %cmp4 = icmp sgt i32 %1, %0
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %cmp4, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  %idxprom5 = sext i32 %j.0 to i64
  %arrayidx6 = getelementptr inbounds i32, ptr %a, i64 %idxprom5
  %3 = load i32, ptr %arrayidx6, align 4
  %add = add nsw i32 %j.0, 1
  %idxprom7 = sext i32 %add to i64
  %arrayidx8 = getelementptr inbounds i32, ptr %a, i64 %idxprom7
  store i32 %3, ptr %arrayidx8, align 4
  %dec = add nsw i32 %j.0, -1
  br label %while.cond, !llvm.loop !8

while.end:                                        ; preds = %land.end
  %add9 = add nsw i32 %j.0, 1
  %idxprom10 = sext i32 %add9 to i64
  %arrayidx11 = getelementptr inbounds i32, ptr %a, i64 %idxprom10
  store i32 %0, ptr %arrayidx11, align 4
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end:                                          ; preds = %for.cond
  ret void
}

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: noinline nounwind uwtable
define internal i32 @bsearch_i(ptr noundef %a, i32 noundef %n, i32 noundef %key) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %if.end, %entry
  %lo.0 = phi i32 [ 0, %entry ], [ %lo.1, %if.end ]
  %hi.0 = phi i32 [ %n, %entry ], [ %hi.1, %if.end ]
  %cmp = icmp slt i32 %lo.0, %hi.0
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %sub = sub nsw i32 %hi.0, %lo.0
  %div = sdiv i32 %sub, 2
  %add = add nsw i32 %lo.0, %div
  %idxprom = sext i32 %add to i64
  %arrayidx = getelementptr inbounds i32, ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %cmp1 = icmp slt i32 %0, %key
  br i1 %cmp1, label %if.then, label %if.else

if.then:                                          ; preds = %while.body
  %add2 = add nsw i32 %add, 1
  br label %if.end

if.else:                                          ; preds = %while.body
  br label %if.end

if.end:                                           ; preds = %if.else, %if.then
  %lo.1 = phi i32 [ %add2, %if.then ], [ %lo.0, %if.else ]
  %hi.1 = phi i32 [ %hi.0, %if.then ], [ %add, %if.else ]
  br label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  %cmp3 = icmp slt i32 %lo.0, %n
  br i1 %cmp3, label %land.lhs.true, label %cond.false

land.lhs.true:                                    ; preds = %while.end
  %idxprom4 = sext i32 %lo.0 to i64
  %arrayidx5 = getelementptr inbounds i32, ptr %a, i64 %idxprom4
  %1 = load i32, ptr %arrayidx5, align 4
  %cmp6 = icmp eq i32 %1, %key
  br i1 %cmp6, label %cond.true, label %cond.false

cond.true:                                        ; preds = %land.lhs.true
  br label %cond.end

cond.false:                                       ; preds = %land.lhs.true, %while.end
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %lo.0, %cond.true ], [ -1, %cond.false ]
  ret i32 %cond
}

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
