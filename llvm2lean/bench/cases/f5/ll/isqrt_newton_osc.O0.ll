; ModuleID = 'll/isqrt_newton_osc.O0raw.ll'
source_filename = "src/isqrt_newton_osc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%u %u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @isqrt(i32 noundef %n) #0 {
entry:
  %cmp = icmp ult i32 %n, 2
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %div = udiv i32 %n, 2
  %and = and i32 %n, 1
  %add = add i32 %div, %and
  br label %while.cond

while.cond:                                       ; preds = %while.body, %if.end
  %x.0 = phi i32 [ %n, %if.end ], [ %y.0, %while.body ]
  %y.0 = phi i32 [ %add, %if.end ], [ %div4, %while.body ]
  %cmp1 = icmp ne i32 %y.0, %x.0
  br i1 %cmp1, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %div2 = udiv i32 %n, %y.0
  %add3 = add i32 %y.0, %div2
  %div4 = udiv i32 %add3, 2
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  br label %return

return:                                           ; preds = %while.end, %if.then
  %retval.0 = phi i32 [ %n, %if.then ], [ %x.0, %while.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %add = add i32 %argc, 2
  %call = call i32 @isqrt(i32 noundef %add)
  %add1 = add i32 %argc, 99
  %call2 = call i32 @isqrt(i32 noundef %add1)
  %mul = mul i32 %argc, 999999
  %call3 = call i32 @isqrt(i32 noundef %mul)
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %call2, i32 noundef %call3)
  %add5 = add i32 %call2, %call3
  %add6 = add i32 %add5, %call
  %and = and i32 %add6, 255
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
