; ModuleID = 'll/fnptr_dispatch.O0raw.ll'
source_filename = "src/fnptr_dispatch.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@table = dso_local global [3 x ptr] [ptr @add, ptr @sub, ptr @mul], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @add(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %add = add nsw i32 %a, %b
  ret i32 %add
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @sub(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %sub = sub nsw i32 %a, %b
  ret i32 %sub
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @mul(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %mul = mul nsw i32 %a, %b
  ret i32 %mul
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @apply(i32 noundef %op, i32 noundef %a, i32 noundef %b) #0 {
entry:
  %idxprom = sext i32 %op to i64
  %arrayidx = getelementptr inbounds [3 x ptr], ptr @table, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  %call = call i32 %0(i32 noundef %a, i32 noundef %b)
  ret i32 %call
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @apply(i32 noundef 0, i32 noundef 3, i32 noundef 4)
  %call1 = call i32 @apply(i32 noundef 1, i32 noundef 10, i32 noundef 3)
  %add = add nsw i32 %call, %call1
  %call2 = call i32 @apply(i32 noundef 2, i32 noundef 5, i32 noundef 6)
  %add3 = add nsw i32 %add, %call2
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
