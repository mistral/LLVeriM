; An int store to a malloc'd block, free, a second malloc (perhaps at the same address), a float
; store and load there: two objects (a block is never reused; LangRef c46feed:3801-3807), so no
; pair. Defined.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 1, ptr %p, align 4, !tbaa !10
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 4)
  store float 2.0, ptr %q, align 4, !tbaa !11
  %f = load float, ptr %q, align 4, !tbaa !11
  call void @free(ptr %q)
  %b = bitcast float %f to i32
  %r = lshr i32 %b, 24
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
