; Hand-written negative case (scripts/neg): `align 4` on an integer parameter of a definition.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'align 4' applied to incompatible type!

define void @g(i32 align 4 %x) {
  ret void
}

define i32 @main() {
  call void @g(i32 0)
  ret i32 0
}
