; llubi lit test inttoptr_oob2.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/inttoptr_oob2.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: UB. Ours: UB (the i64 store at the block + 5 is misaligned).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %alloc = alloca i32
  ; Another memory object with high address.
  %alloc2 = alloca i32, align 256
  %int = ptrtoint ptr %alloc to i64
  %ptr = inttoptr i64 %int to ptr

  %ptr_oob = getelementptr i8, ptr %ptr, i64 5
  %ptr_inbounds_resolved = getelementptr inbounds i8, ptr %ptr, i64 4
  %ptr_inbounds_oob = getelementptr inbounds i8, ptr %ptr, i64 5

  ; We cannot resolve to any exposed provenance.
  store i64 0, ptr %ptr_oob

  ret void
}
