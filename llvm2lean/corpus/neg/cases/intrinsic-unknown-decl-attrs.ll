; Hand-written negative case (scripts/neg). A name in llvm.* that LLVM does not know as an intrinsic
; keeps its written attributes, which the verifier checks. The front end takes every llvm.*
; declaration as an intrinsic, whose written attributes LLVM replaces (UpgradeIntrinsicFunction),
; and does not check them; listed in corpus/neg/known.tsv.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'readonly and writeonly' are incompatible!

declare void @llvm.not.an.intrinsic(ptr readonly writeonly)
define i32 @main() {
entry:
  ret i32 0
}
