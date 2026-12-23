; A Clang-style type node {"int", char, 0} attached directly as a tag, and the struct-path tag
; (int, int, 0) on that same node. The upgrade (as LLVM's reader does it) turns the first into a
; tag on another node, {"int", char}; neither (node, 0) reaches the other, so the two int accesses
; are noalias, and LLVM answers NoAlias too. UB with the
; upgrade; with scalar-format tags read as unknown it would be unsupported.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4, !tbaa !2
  %v = load i32, ptr %p, align 4, !tbaa !10
  ret i32 %v
}

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"float", !1, i64 0}
!4 = !{!"short", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!3, !3, i64 0}
!12 = !{!1, !1, i64 0}
!13 = !{!4, !4, i64 0}
