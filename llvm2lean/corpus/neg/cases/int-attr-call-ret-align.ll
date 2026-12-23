; Hand-written negative case (scripts/neg): `align 4` on the integer result of a call. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'align 4' applied to incompatible type!

declare i32 @f()

define i32 @main() {
  %r = call align 4 i32 @f()
  ret i32 0
}
