; Hand-written negative case (scripts/neg): `dereferenceable(4)` on an integer value.
; LLVM's verifier rejects pointer-only attributes on a non-pointer value.
; A control: Module.wf already rejects it (ParamAttrs.okFor).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'dereferenceable(4)' applied to incompatible type!

declare dereferenceable(4) i32 @f()

define i32 @main() {
  ret i32 0
}
