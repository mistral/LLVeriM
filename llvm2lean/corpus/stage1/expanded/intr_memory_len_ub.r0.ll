; Expanded by scripts/difftest/expand_lit.py from intr_memory_len_ub.ll, RUN line 0.
; RUN: sed 's/memcpy_len_overflow/memcpy_len_overflow/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=Cmemcpy_len_overflowY
; RUN: sed 's/memcpy_len_overflow/memset_len_overflow/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=SET

define void @main() {
  call void @memcpy_len_overflow()
  ret void
}

define void @memcpy_len_overflow() {
  %src = alloca [4 x i8], align 1
  %dst = alloca [4 x i8], align 1
  call void @llvm.memcpy.p0.p0.i128(ptr %dst, ptr %src, i128 18446744073709551616, i1 false)
  ret void
}

define void @memset_len_overflow() {
  %dst = alloca [4 x i8], align 1
  call void @llvm.memset.p0.i128(ptr %dst, i8 0, i128 18446744073709551616, i1 false)
  ret void
}

; Cmemcpy_len_overflowY: Entering function: main
; Cmemcpy_len_overflowY: Entering function: memcpy_len_overflow
; Cmemcpy_len_overflowY: Immediate UB detected: Memory transfer intrinsic length overflows uint64_t.
; Cmemcpy_len_overflowY: error: Execution of function 'main' failed.

; SET: Entering function: main
; SET: Entering function: memset_len_overflow
; SET: Immediate UB detected: memset called with length overflows uint64_t.
; SET: error: Execution of function 'main' failed.
