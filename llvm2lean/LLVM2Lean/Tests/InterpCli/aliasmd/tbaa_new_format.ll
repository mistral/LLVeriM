; Size-aware ("new format") TBAA, which LangRef at the pin does not document: int and float tags
; that LLVM's isNewFormatTypeNode path calls NoAlias. Our relation calls new-format tags unknown,
; so the float load reading the int store is unsupported.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4, !tbaa !30
  %f = load float, ptr %p, align 4, !tbaa !34
  %b = bitcast float %f to i32
  ret i32 %b
}

!1 = !{!"root"}
!2 = !{!1, i64 1, !"omnipotent char"}
!3 = !{!2, i64 4, !"int"}
!4 = !{!2, i64 4, !"float"}
!30 = !{!3, !3, i64 0, i64 4}
!34 = !{!4, !4, i64 0, i64 4}
