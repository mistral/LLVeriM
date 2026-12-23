; ModuleID = 'll/restrict_alias.O0raw.ll'
source_filename = "src/restrict_alias.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local void @accum(ptr noalias noundef %dst, ptr noalias noundef %src) #0 {
entry:
  %0 = load i32, ptr %src, align 4
  %1 = load i32, ptr %dst, align 4
  %add = add nsw i32 %1, %0
  store i32 %add, ptr %dst, align 4
  %2 = load i32, ptr %src, align 4
  %3 = load i32, ptr %dst, align 4
  %add1 = add nsw i32 %3, %2
  store i32 %add1, ptr %dst, align 4
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca i32, align 4
  store i32 3, ptr %x, align 4
  call void @accum(ptr noundef %x, ptr noundef %x)
  %0 = load i32, ptr %x, align 4
  ret i32 %0
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
