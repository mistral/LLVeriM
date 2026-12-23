; Hand-written negative case (scripts/neg): `byval(i32)` on an integer value.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; A control: Module.wf already rejects it (ParamAttrs.okFor).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'byval(i32)' applied to incompatible type!

declare void @f(i32 byval(i32))

define i32 @main() {
  ret i32 0
}
