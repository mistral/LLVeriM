; Hand-written negative case (scripts/neg): `zeroext` on a pointer parameter of a declaration.
; LLVM's verifier rejects integer-only attributes on a non-integer value through
; Verifier/2007-12-21-InvokeParamAttrs.ll, which we reject for another reason.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'zeroext' applied to incompatible type!

declare void @f(ptr zeroext)

define i32 @main() {
  ret i32 0
}
