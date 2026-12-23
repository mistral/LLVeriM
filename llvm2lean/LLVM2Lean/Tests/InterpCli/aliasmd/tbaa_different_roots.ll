; An int store under one root, a float load under another: "an unknown aliasing relationship"
; (LangRef c46feed:7541-7544), so the tags alias. Defined.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 9, ptr %p, align 4, !tbaa !10
  %f = load float, ptr %p, align 4, !tbaa !43
  %b = bitcast float %f to i32
  ret i32 %b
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
!40 = !{!"Other TBAA"}
!41 = !{!"omnipotent char", !40, i64 0}
!42 = !{!"float", !41, i64 0}
!43 = !{!42, !42, i64 0}
