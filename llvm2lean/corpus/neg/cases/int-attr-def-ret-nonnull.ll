; Hand-written negative case (scripts/neg): `nonnull` on the integer return of a definition. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nonnull' applied to incompatible type!

define nonnull i32 @g() {
  ret i32 0
}

define i32 @main() {
  %r = call i32 @g()
  ret i32 %r
}
