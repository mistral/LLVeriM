; ModuleID = 'll/gcd_div0.O0raw.ll'
source_filename = "src/gcd_div0.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @gcd(i32 noundef %a, i32 noundef %b) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %b.addr.0 = phi i32 [ %b, %entry ], [ %rem, %while.body ]
  %a.addr.0 = phi i32 [ %a, %entry ], [ %b.addr.0, %while.body ]
  %cmp = icmp ne i32 %b.addr.0, 0
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %rem = urem i32 %b.addr.0, %a.addr.0
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  ret i32 %a.addr.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @gcd(i32 noundef 1071, i32 noundef 462)
  %call1 = call i32 @gcd(i32 noundef 0, i32 noundef 5)
  %add = add i32 %call, %call1
  %call2 = call i32 @gcd(i32 noundef 7, i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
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
