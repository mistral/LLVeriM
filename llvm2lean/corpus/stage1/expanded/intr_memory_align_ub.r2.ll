; Expanded by scripts/difftest/expand_lit.py from intr_memory_align_ub.ll, RUN line 2.
; RUN: sed 's/memset_misaligned_dst/memcpy_misaligned_dst/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=Cmemset_misaligned_dstY-DST
; RUN: sed 's/memset_misaligned_dst/memcpy_misaligned_src/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=Cmemset_misaligned_dstY-SRC
; RUN: sed 's/memset_misaligned_dst/memset_misaligned_dst/g' %s | not llubi --verbose 2>&1 | FileCheck %s --check-prefix=SET-DST

define void @main() {
  call void @memset_misaligned_dst()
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

; Cmemset_misaligned_dstY-DST: Entering function: main
; Cmemset_misaligned_dstY-DST: Entering function: memcpy_misaligned_dst
; Cmemset_misaligned_dstY-DST: Immediate UB detected: Memory transfer intrinsic with poison destination pointer.
; Cmemset_misaligned_dstY-DST: error: Execution of function 'main' failed.

; Cmemset_misaligned_dstY-SRC: Entering function: main
; Cmemset_misaligned_dstY-SRC: Entering function: memcpy_misaligned_src
; Cmemset_misaligned_dstY-SRC: Immediate UB detected: Memory transfer intrinsic with poison source pointer.
; Cmemset_misaligned_dstY-SRC: error: Execution of function 'main' failed.

; SET-DST: Entering function: main
; SET-DST: Entering function: memset_misaligned_dst
; SET-DST: Immediate UB detected: memset called with poison destination pointer.
; SET-DST: error: Execution of function 'main' failed.
