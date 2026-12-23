; ModuleID = 'sgdk-pr-295__buggy.ll'
source_filename = "src/maths.c"
; Normalized scalar verification fixture; the original target directives were:
; target datalayout = "E-m:e-p:32:16:32-i8:8:8-i16:16:16-i32:16:32-n8:16:32-a:0:16-S16"
; target triple = "m68k-unknown-unknown-elf"
; They remain comments because this function uses only target-independent
; fixed-width integer operations and LLVM2Lean rejects big-endian layouts.

; Function Attrs: alwaysinline nounwind
define dso_local signext i16 @fix16Round(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = mul nsw i32 %2, 64
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = add nsw i32 %8, 64
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = and i32 %11, 65472
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = and i32 %15, 65472
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }

!llvm.module.flags = !{!0, !1}
!llvm.ident = !{!2}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 7, !"frame-pointer", i32 2}
!2 = !{!"Ubuntu clang version 14.0.0-1ubuntu1.1"}
