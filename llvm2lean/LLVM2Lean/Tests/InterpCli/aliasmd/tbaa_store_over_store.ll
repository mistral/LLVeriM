; An int store, then a float store over the same bytes, then a float load. The load reads the
; float store (same tag); the two stores are a noalias pair on one object that no read links:
; an R-object pair.
; UB: every pair of memory accesses with noalias tags (LangRef c46feed:7598-7600; LICM acts on
; two stores, corpus/llvm-readings/c78-tbaa-two-stores.ll).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 1, ptr %p, align 4, !tbaa !10
  store float 2.0, ptr %p, align 4, !tbaa !11
  %f = load float, ptr %p, align 4, !tbaa !11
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
