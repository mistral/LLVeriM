; Expanded by scripts/difftest/expand_lit.py from intr_memory_align_ub.ll, RUN line 1.
; RUN: sed 's/memcpy_misaligned_src/memcpy_misaligned_dst/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=Cmemcpy_misaligned_srcY-DST
; RUN: sed 's/memcpy_misaligned_src/memcpy_misaligned_src/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=Cmemcpy_misaligned_srcY-SRC
; RUN: sed 's/memcpy_misaligned_src/memset_misaligned_dst/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=SET-DST

define void @main() {
  call void @memcpy_misaligned_src()
  ret void
}

define void @memcpy_misaligned_dst() {
  %src = alloca [4 x i8], align 2
  %dst = alloca [4 x i8], align 2
  %dst1 = getelementptr i8, ptr %dst, i64 1
  call void @llvm.memcpy.p0.p0.i8(ptr align 2 %dst1, ptr align 1 %src, i8 1, i1 false)
  ret void
}

define void @memcpy_misaligned_src() {
  %src = alloca [4 x i8], align 1
  %dst = alloca [4 x i8], align 2
  %src1 = getelementptr i8, ptr %src, i64 1
  call void @llvm.memcpy.p0.p0.i8(ptr align 1 %dst, ptr align 2 %src1, i8 1, i1 false)
  ret void
}

define void @memset_misaligned_dst() {
  %dst = alloca [4 x i8], align 1
  %dst1 = getelementptr i8, ptr %dst, i64 1
  call void @llvm.memset.p0.i8(ptr align 2 %dst1, i8 0, i8 1, i1 false)
  ret void
}

; Cmemcpy_misaligned_srcY-DST: Entering function: main
; Cmemcpy_misaligned_srcY-DST: Entering function: memcpy_misaligned_dst
; Cmemcpy_misaligned_srcY-DST: Immediate UB detected: Memory transfer intrinsic with poison destination pointer.
; Cmemcpy_misaligned_srcY-DST: error: Execution of function 'main' failed.

; Cmemcpy_misaligned_srcY-SRC: Entering function: main
; Cmemcpy_misaligned_srcY-SRC: Entering function: memcpy_misaligned_src
; Cmemcpy_misaligned_srcY-SRC: Immediate UB detected: Memory transfer intrinsic with poison source pointer.
; Cmemcpy_misaligned_srcY-SRC: error: Execution of function 'main' failed.

; SET-DST: Entering function: main
; SET-DST: Entering function: memset_misaligned_dst
; SET-DST: Immediate UB detected: memset called with poison destination pointer.
; SET-DST: error: Execution of function 'main' failed.
