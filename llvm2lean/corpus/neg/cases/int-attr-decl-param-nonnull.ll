; Hand-written negative case (scripts/neg): `nonnull` on an integer parameter of a declaration.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nonnull' applied to incompatible type!

declare void @f(i32 nonnull)

define i32 @main() {
  ret i32 0
}
