; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2391 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute writable and memory without argmem: write are incompatible!

declare void @f(ptr writable) memory(read)
define i32 @main() {
entry:
  ret i32 0
}
