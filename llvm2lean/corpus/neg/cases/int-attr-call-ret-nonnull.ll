; Hand-written negative case (scripts/neg): `nonnull` on the integer result of a call. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nonnull' applied to incompatible type!

declare i32 @f()

define i32 @main() {
  %r = call nonnull i32 @f()
  ret i32 0
}
