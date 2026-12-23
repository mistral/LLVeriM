; A store to field b tagged (S, int, 4), then a load of the same bytes as a plain int (int, int, 0):
; (S, 4) reaches (int, 0). Defined.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %s = alloca { i32, i32 }, align 4
  %b = getelementptr inbounds i8, ptr %s, i64 4
  store i32 3, ptr %b, align 4, !tbaa !32
  %v = load i32, ptr %b, align 4, !tbaa !10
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
!30 = !{!"S", !2, i64 0, !2, i64 4}
!32 = !{!30, !2, i64 4}
