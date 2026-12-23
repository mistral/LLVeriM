; A pending ambiguity (two loads of untagged bytes with noalias tags, R-object only), then an
; R-reads UB pair (an int store read by a float load). Later UB makes the run UB under every
; reading of the earlier ambiguity. UB.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg)

define i32 @main() {
entry:
  %p = alloca i32, align 4
  call void @llvm.memset.p0.i64(ptr align 4 %p, i8 0, i64 4, i1 false)
  %i = load i32, ptr %p, align 4, !tbaa !10
  %f0 = load float, ptr %p, align 4, !tbaa !11
  store i32 7, ptr %p, align 4, !tbaa !10
  %f = load float, ptr %p, align 4, !tbaa !11
  %b = bitcast float %f to i32
  %r = add i32 %b, %i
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
