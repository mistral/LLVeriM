; Hand-written negative case (scripts/neg): `captures(none)` on an integer parameter of a
; definition. LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'captures(none)' applied to incompatible type!

define void @g(i32 captures(none) %x) {
  ret void
}

define i32 @main() {
  call void @g(i32 0)
  ret i32 0
}
