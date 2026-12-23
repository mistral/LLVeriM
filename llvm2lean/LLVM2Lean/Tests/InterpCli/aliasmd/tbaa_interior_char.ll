; An int store, a char store at its first byte, a float load of the four bytes: byte 0 was last
; written by the char store (aliases float), bytes 1-3 by the int store (noalias with float). UB.
; TypeSanitizer types an object at its first byte: in its writes-always mode the char store
; retypes byte 0 and the float load gets no report; the default mode reports it.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 0, ptr %p, align 4, !tbaa !10
  store i8 1, ptr %p, align 4, !tbaa !12
  %f = load float, ptr %p, align 4, !tbaa !11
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
