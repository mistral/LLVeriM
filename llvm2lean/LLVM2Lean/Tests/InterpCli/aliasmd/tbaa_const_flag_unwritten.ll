; A load whose tag has the constant flag (4th operand 1, LangRef c46feed:7671-7676) of a global
; never written after its initialiser. "Unchanging" holds under every reading: defined once the
; flag is judged against the writes. The first stage of --exact answers unsupported at any
; execution of a constant-flagged access.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 5, align 4

define i32 @main() {
entry:
  %v = load i32, ptr @g, align 4, !tbaa !20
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
!20 = !{!2, !2, i64 0, i64 1}
