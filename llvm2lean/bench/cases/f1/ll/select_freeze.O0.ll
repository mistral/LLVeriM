; ModuleID = 'll/select_freeze.O0raw.ll'
source_filename = "src/select_freeze.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @clamp_add(i32 noundef %a, i32 noundef %b, i32 noundef %lim) #0 {
entry:
  %cmp = icmp sgt i32 %a, %lim
  br i1 %cmp, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  br label %cond.end

cond.false:                                       ; preds = %entry
  %add = add nsw i32 %a, %b
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %lim, %cond.true ], [ %add, %cond.false ]
  ret i32 %cond
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @same_twice() #0 {
entry:
  %0 = freeze i32 poison
  %xor = xor i32 %0, %0
  %or = or i32 %0, 1
  %and = and i32 %or, 1
  %add = add nsw i32 %xor, %and
  ret i32 %add
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @clamp_add(i32 noundef 2147483647, i32 noundef 1, i32 noundef 0)
  %call1 = call i32 @clamp_add(i32 noundef 1, i32 noundef 2, i32 noundef 10)
  %add = add nsw i32 %call, %call1
  %call2 = call i32 @same_twice()
  %add3 = add nsw i32 %add, %call2
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add3)
  ret i32 %add3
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
