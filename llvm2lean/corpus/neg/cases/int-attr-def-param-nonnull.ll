; Hand-written negative case (scripts/neg): `nonnull` on an integer parameter of a definition.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'nonnull' applied to incompatible type!

define void @g(i32 nonnull %x) {
  ret void
}

define i32 @main() {
  call void @g(i32 0)
  ret i32 0
}
