; Two fields at one offset that both lead to int: U3 = {S1 @0, S4 @0}, S1 = {int @0, int @4},
; S4 = {int @0, float @4}. A store tagged (S1, int, 0) read by a load tagged (U3, int, 0): the pair
; aliases if the field at U3's offset 0 is S1 and not if it is S4. The answer depends on the
; choice: unsupported. (LLVM takes the last field, S4, and answers NoAlias.)
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %u = alloca { i32, i32 }, align 4
  store i32 2, ptr %u, align 4, !tbaa !34
  %v = load i32, ptr %u, align 4, !tbaa !35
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
!30 = !{!"S1", !2, i64 0, !2, i64 4}
!31 = !{!"S4", !2, i64 0, !3, i64 4}
!32 = !{!"U3", !30, i64 0, !31, i64 0}
!34 = !{!30, !2, i64 0}
!35 = !{!32, !2, i64 0}
