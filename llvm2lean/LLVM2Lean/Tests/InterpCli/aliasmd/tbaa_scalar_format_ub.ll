; Scalar-format tags, a type node attached directly (!{name, parent}): LLVM's reader upgrades them
; to (N, N, 0) (AutoUpgrade's UpgradeTBAANode, the same at llvmorg-23.1.3 and c46feed), and the
; front end upgrades them alike. The upgraded int and float tags are noalias, and the float load
; reads the int store. UB.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4, !tbaa !2
  %f = load float, ptr %p, align 4, !tbaa !3
  %b = bitcast float %f to i32
  ret i32 %b
}

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0}
!2 = !{!"int", !1}
!3 = !{!"float", !1}
