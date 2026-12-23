; ModuleID = 'll/loops.O0raw.ll'
source_filename = "src/loops.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%u %u %u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %s1.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %cmp = icmp ult i32 %i.0, 1000
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul i32 %i.0, %i.0
  %add = add i32 %s1.0, %mul
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.end
  %j.0 = phi i32 [ 0, %for.end ], [ %add3, %while.body ]
  %s2.0 = phi i32 [ 0, %for.end ], [ %add2, %while.body ]
  %cmp1 = icmp ult i32 %j.0, 77
  br i1 %cmp1, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %shr = lshr i32 %j.0, 1
  %xor = xor i32 %j.0, %shr
  %add2 = add i32 %s2.0, %xor
  %add3 = add i32 %j.0, 3
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  br label %do.body

do.body:                                          ; preds = %do.cond, %while.end
  %k.0 = phi i32 [ 10, %while.end ], [ %dec, %do.cond ]
  %s3.0 = phi i32 [ 0, %while.end ], [ %add5, %do.cond ]
  %mul4 = mul i32 %s3.0, 3
  %add5 = add i32 %mul4, %k.0
  br label %do.cond

do.cond:                                          ; preds = %do.body
  %dec = add i32 %k.0, -1
  %tobool = icmp ne i32 %dec, 0
  br i1 %tobool, label %do.body, label %do.end, !llvm.loop !8

do.end:                                           ; preds = %do.cond
  br label %for.cond6

for.cond6:                                        ; preds = %for.inc22, %do.end
  %a.0 = phi i32 [ 0, %do.end ], [ %inc23, %for.inc22 ]
  %nest.0 = phi i32 [ 0, %do.end ], [ %nest.1, %for.inc22 ]
  %cmp7 = icmp slt i32 %a.0, 20
  br i1 %cmp7, label %for.body8, label %for.end24

for.body8:                                        ; preds = %for.cond6
  br label %for.cond9

for.cond9:                                        ; preds = %for.inc19, %for.body8
  %nest.1 = phi i32 [ %nest.0, %for.body8 ], [ %nest.2, %for.inc19 ]
  %b.0 = phi i32 [ %a.0, %for.body8 ], [ %inc20, %for.inc19 ]
  %cmp10 = icmp slt i32 %b.0, 20
  br i1 %cmp10, label %for.body11, label %for.end21

for.body11:                                       ; preds = %for.cond9
  %add12 = add nsw i32 %a.0, %b.0
  %rem = srem i32 %add12, 7
  %cmp13 = icmp eq i32 %rem, 0
  br i1 %cmp13, label %if.then, label %if.end

if.then:                                          ; preds = %for.body11
  br label %for.inc19

if.end:                                           ; preds = %for.body11
  %cmp14 = icmp sgt i32 %b.0, 17
  br i1 %cmp14, label %if.then15, label %if.end16

if.then15:                                        ; preds = %if.end
  br label %for.end21

if.end16:                                         ; preds = %if.end
  %mul17 = mul nsw i32 %a.0, %b.0
  %add18 = add i32 %nest.1, %mul17
  br label %for.inc19

for.inc19:                                        ; preds = %if.end16, %if.then
  %nest.2 = phi i32 [ %nest.1, %if.then ], [ %add18, %if.end16 ]
  %inc20 = add nsw i32 %b.0, 1
  br label %for.cond9, !llvm.loop !9

for.end21:                                        ; preds = %if.then15, %for.cond9
  br label %for.inc22

for.inc22:                                        ; preds = %for.end21
  %inc23 = add nsw i32 %a.0, 1
  br label %for.cond6, !llvm.loop !10

for.end24:                                        ; preds = %for.cond6
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %s1.0, i32 noundef %s2.0, i32 noundef %add5, i32 noundef %nest.0)
  %add25 = add i32 %s1.0, %s2.0
  %add26 = add i32 %add25, %add5
  %add27 = add i32 %add26, %nest.0
  %and = and i32 %add27, 127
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
