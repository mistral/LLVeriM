; ModuleID = 'll/long_double.O0raw.ll'
source_filename = "src/long_double.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%g\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local x86_fp80 @add_ld(x86_fp80 noundef %a, x86_fp80 noundef %b) #0 {
entry:
  %add = fadd x86_fp80 %a, %b
  ret x86_fp80 %add
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call x86_fp80 @add_ld(x86_fp80 noundef 1.000000e+00, x86_fp80 noundef f0x3FC38000000000000000)
  %sub = fsub x86_fp80 %call, 1.000000e+00
  %conv = fptrunc x86_fp80 %sub to double
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, double noundef %conv)
  %cmp = fcmp ogt double %conv, 0.000000e+00
  %conv2 = zext i1 %cmp to i32
  ret i32 %conv2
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
