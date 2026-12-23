; Hand-written negative case (scripts/neg): `nest` on an integer parameter of a declaration. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nest' applied to incompatible type!

declare void @f(i32 nest)

define i32 @main() {
  ret i32 0
}
