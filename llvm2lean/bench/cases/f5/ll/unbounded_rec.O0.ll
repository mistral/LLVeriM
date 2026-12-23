; ModuleID = 'll/unbounded_rec.O0raw.ll'
source_filename = "src/unbounded_rec.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @depth(i32 noundef %n, ptr noundef %p) #0 {
entry:
  %local = alloca i32, align 4
  store i32 %n, ptr %local, align 4
  %add = add i32 %n, 1
  %call = call i32 @depth(i32 noundef %add, ptr noundef %local)
  %0 = load i32, ptr %p, align 4
  %add1 = add i32 %call, %0
  ret i32 %add1
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %z = alloca i32, align 4
  store i32 %argc, ptr %z, align 4
  %call = call i32 @depth(i32 noundef 0, ptr noundef %z)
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
