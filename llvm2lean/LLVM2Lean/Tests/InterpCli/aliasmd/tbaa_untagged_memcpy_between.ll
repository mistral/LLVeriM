; An int store to p, an untagged memcpy into p, a float load of p: the load reads the memcpy's
; untagged bytes, so no R-reads pair; the int store and the float load are R-object only.
; UB: every pair of memory accesses with noalias tags (LangRef c46feed:7598-7600; LICM acts on
; two stores, corpus/llvm-readings/c78-tbaa-two-stores.ll).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

define i32 @main() {
entry:
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 3, ptr %p, align 4, !tbaa !10
  store i32 9, ptr %q, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 %q, i64 4, i1 false)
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
