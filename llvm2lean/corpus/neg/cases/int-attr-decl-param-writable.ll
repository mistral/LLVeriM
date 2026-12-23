; Hand-written negative case (scripts/neg): `writable` on an integer value.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; A control: Module.wf already rejects it (ParamAttrs.okFor).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'writable' applied to incompatible type!

declare void @f(i32 writable)

define i32 @main() {
  ret i32 0
}
