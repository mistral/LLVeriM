; An int store in one lifetime of an alloca, a float load in the next: lifetime.start writes the
; block untagged (its bytes are poison again), so the load reads no tagged store; one alloca is
; one object across lifetimes (LangRef c46feed:24661-24672), so the pair is R-object only.
; UB: every pair of memory accesses with noalias tags (LangRef c46feed:7598-7600; LICM acts on
; two stores, corpus/llvm-readings/c78-tbaa-two-stores.ll).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.lifetime.start.p0(ptr captures(none))
declare void @llvm.lifetime.end.p0(ptr captures(none))

define i32 @main() {
entry:
  %p = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %p)
  store i32 3, ptr %p, align 4, !tbaa !10
  call void @llvm.lifetime.end.p0(ptr %p)
  call void @llvm.lifetime.start.p0(ptr %p)
  %f = load float, ptr %p, align 4, !tbaa !11
  call void @llvm.lifetime.end.p0(ptr %p)
  ret i32 0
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
