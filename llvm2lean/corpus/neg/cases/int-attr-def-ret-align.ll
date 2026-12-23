; Hand-written negative case (scripts/neg): `align 4` on the integer return of a definition. LLVM's
; verifier rejects pointer-only attributes on a non-pointer value.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'align 4' applied to incompatible type!

define align 4 i32 @g() {
  ret i32 0
}

define i32 @main() {
  %r = call i32 @g()
  ret i32 %r
}
