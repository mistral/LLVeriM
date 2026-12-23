; ModuleID = 'll/bitfield_init.O0raw.ll'
source_filename = "src/bitfield_init.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @setlo(i32 noundef %v) #0 {
entry:
  %0 = trunc i32 %v to i8
  %bf.value = and i8 %0, 7
  %bf.clear = and i8 undef, -8
  %bf.set = or i8 %bf.clear, %bf.value
  %bf.result.cast = zext i8 %bf.value to i32
  %bf.clear2 = and i8 %bf.set, 7
  %bf.cast = zext i8 %bf.clear2 to i32
  ret i32 %bf.cast
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @setlo(i32 noundef 5)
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
