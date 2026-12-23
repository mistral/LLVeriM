; A write-after-read across iterations: iteration i loads a[i+1] as float, iteration i+1 then
; stores a[i+1] as int. No load reads a noalias store (each float load reads the float
; initialiser), so no R-reads pair; the pair is R-object only, which LLVM's loop vectoriser does
; exploit.
; UB: every pair of memory accesses with noalias tags (LangRef c46feed:7598-7600; LICM acts on
; two stores, corpus/llvm-readings/c78-tbaa-two-stores.ll).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca [5 x float], align 16
  br label %init

init:
  %k = phi i64 [ 0, %entry ], [ %k1, %init ]
  %pk = getelementptr inbounds float, ptr %a, i64 %k
  %fk = sitofp i64 %k to float
  store float %fk, ptr %pk, align 4, !tbaa !11
  %k1 = add nuw nsw i64 %k, 1
  %kd = icmp eq i64 %k1, 5
  br i1 %kd, label %loop, label %init

loop:
  %i = phi i64 [ 0, %init ], [ %i1, %loop ]
  %s = phi float [ 0.0, %init ], [ %s1, %loop ]
  %pi = getelementptr inbounds float, ptr %a, i64 %i
  store i32 100, ptr %pi, align 4, !tbaa !10
  %i1 = add nuw nsw i64 %i, 1
  %pn = getelementptr inbounds float, ptr %a, i64 %i1
  %x = load float, ptr %pn, align 4, !tbaa !11
  %s1 = fadd float %s, %x
  %d = icmp eq i64 %i1, 4
  br i1 %d, label %exit, label %loop

exit:
  %r = fptosi float %s1 to i32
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
