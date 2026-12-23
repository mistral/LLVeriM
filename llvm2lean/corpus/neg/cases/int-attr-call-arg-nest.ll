; Hand-written negative case (scripts/neg): `nest` on an integer argument of a call. LLVM's verifier
; rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nest' applied to incompatible type!

declare void @f(i32)

define i32 @main() {
  call void @f(i32 nest 0)
  ret i32 0
}
