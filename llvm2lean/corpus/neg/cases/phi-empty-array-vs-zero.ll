; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3400 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: PHI node has multiple entries for the same basic block with different incoming values!

define i32 @main(i1 %c) {
entry:
  br i1 %c, label %a, label %a
a:
  %x = phi [0 x i32] [ [], %entry ], [ zeroinitializer, %entry ]
  ret i32 0
}
