; Hand-written negative case (scripts/neg): `captures(none)` on an integer argument of a call.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'captures(none)' applied to incompatible type!

declare void @f(i32)

define i32 @main() {
  call void @f(i32 captures(none) 0)
  ret i32 0
}
