; Hand-written negative case (scripts/neg): `align 4` on an integer parameter of a declaration.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'align 4' applied to incompatible type!

declare void @f(i32 align 4)

define i32 @main() {
  ret i32 0
}
