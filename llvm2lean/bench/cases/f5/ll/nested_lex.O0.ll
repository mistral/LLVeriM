; ModuleID = 'll/nested_lex.O0raw.ll'
source_filename = "src/nested_lex.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @nested(i32 noundef %a, i32 noundef %b0) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.end, %entry
  %steps.0 = phi i32 [ 0, %entry ], [ %inc5, %while.end ]
  %a.addr.0 = phi i32 [ %a, %entry ], [ %dec4, %while.end ]
  %cmp = icmp ne i32 %a.addr.0, 0
  br i1 %cmp, label %while.body, label %while.end6

while.body:                                       ; preds = %while.cond
  br label %while.cond1

while.cond1:                                      ; preds = %while.body3, %while.body
  %steps.1 = phi i32 [ %steps.0, %while.body ], [ %inc, %while.body3 ]
  %b.0 = phi i32 [ %b0, %while.body ], [ %dec, %while.body3 ]
  %cmp2 = icmp ne i32 %b.0, 0
  br i1 %cmp2, label %while.body3, label %while.end

while.body3:                                      ; preds = %while.cond1
  %dec = add i32 %b.0, -1
  %inc = add i32 %steps.1, 1
  br label %while.cond1, !llvm.loop !5

while.end:                                        ; preds = %while.cond1
  %dec4 = add i32 %a.addr.0, -1
  %inc5 = add i32 %steps.1, 1
  br label %while.cond, !llvm.loop !7

while.end6:                                       ; preds = %while.cond
  ret i32 %steps.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %add = add i32 %argc, 2
  %add1 = add i32 %argc, 3
  %call = call i32 @nested(i32 noundef %add, i32 noundef %add1)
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
