; Hand-written negative case (scripts/neg): `signext` on a pointer argument of a call. LLVM's
; verifier rejects integer-only attributes on a non-integer value through
; Verifier/2007-12-21-InvokeParamAttrs.ll, which we reject for another reason.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'signext' applied to incompatible type!

declare void @f(ptr)

define i32 @main() {
  call void @f(ptr signext null)
  ret i32 0
}
