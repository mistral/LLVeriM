; An int store, then a short load of its high half (bytes 2-3): those bytes' last write is the int
; store, and int and short are noalias. UB. (TypeSanitizer: "accesses part of an existing object".)
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 287454020, ptr %p, align 4, !tbaa !10
  %h = getelementptr inbounds i8, ptr %p, i64 2
  %s = load i16, ptr %h, align 2, !tbaa !13
  %z = zext i16 %s to i32
  %r = lshr i32 %z, 8
  ret i32 %r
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
