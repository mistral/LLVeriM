; Hand-written negative case (scripts/neg): LLVM's TBAA verifier rejects an access type the walk
; from the base does not reach (`:8068-8069`) (`TBAAVerifier`, Verifier.cpp at llvmorg-23.1.3). The
; elaborator checks it (`Elab.verifyAliasMd`).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Did not see access type in access path!

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @f(ptr %p) {
entry:
  store i32 0, ptr %p, align 4, !tbaa !10
  ret void
}

!0 = !{!"root"}
!1 = !{!"char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"float", !1, i64 0}
!5 = !{!"S", !3, i64 0, !2, i64 4}
!10 = !{!5, !2, i64 0}
