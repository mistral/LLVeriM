; Hand-written negative case (scripts/neg): `noalias` on the integer result of a call. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'noalias' applied to incompatible type!

declare i32 @f()

define i32 @main() {
  %r = call noalias i32 @f()
  ret i32 0
}
