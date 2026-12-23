; An int load of a constant global, then a float store to it: the store to constant memory is UB
; of the step itself, judged before the alias pair it would also form (an R-object pair, which
; alone would be unsupported). UB, with the base message.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@c = constant i32 5, align 4

define i32 @main() {
entry:
  %v = load i32, ptr @c, align 4, !tbaa !10
  store float 1.0, ptr @c, align 4, !tbaa !11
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
