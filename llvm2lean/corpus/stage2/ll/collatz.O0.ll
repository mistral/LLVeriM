; ModuleID = 'll/collatz.O0raw.ll'
source_filename = "src/collatz.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %arg.0 = phi i32 [ 0, %entry ], [ %arg.1, %for.inc ]
  %best.0 = phi i32 [ 0, %entry ], [ %best.1, %for.inc ]
  %n.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp ult i32 %n.0, 3000
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %conv = zext i32 %n.0 to i64
  %call = call i32 @steps(i64 noundef %conv)
  %cmp1 = icmp ugt i32 %call, %best.0
  br i1 %cmp1, label %if.then, label %if.end

if.then:                                          ; preds = %for.body
  br label %if.end

if.end:                                           ; preds = %if.then, %for.body
  %arg.1 = phi i32 [ %n.0, %if.then ], [ %arg.0, %for.body ]
  %best.1 = phi i32 [ %call, %if.then ], [ %best.0, %for.body ]
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc = add i32 %n.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call3 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %arg.0, i32 noundef %best.0)
  %and = and i32 %best.0, 127
  ret i32 %and
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @steps(i64 noundef %n) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %cond.end, %entry
  %s.0 = phi i32 [ 0, %entry ], [ %inc, %cond.end ]
  %n.addr.0 = phi i64 [ %n, %entry ], [ %cond, %cond.end ]
  %cmp = icmp ne i64 %n.addr.0, 1
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %and = and i64 %n.addr.0, 1
  %tobool = icmp ne i64 %and, 0
  br i1 %tobool, label %cond.true, label %cond.false

cond.true:                                        ; preds = %while.body
  %mul = mul i64 3, %n.addr.0
  %add = add i64 %mul, 1
  br label %cond.end

cond.false:                                       ; preds = %while.body
  %div = udiv i64 %n.addr.0, 2
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i64 [ %add, %cond.true ], [ %div, %cond.false ]
  %inc = add i32 %s.0, 1
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  ret i32 %s.0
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
