; llubi lit test inttoptr.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/inttoptr.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: ret 0. Ours: ret 0.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %ptr1 = inttoptr i64 0 to ptr
  %ptr2 = inttoptr i8 255 to ptr
  %ptr3 = inttoptr i128 -1 to ptr
  %alloc = alloca i32
  %off = ptrtoint ptr %alloc to i64
  %gep = getelementptr i8, ptr %ptr1, i64 %off
  %cast = inttoptr i64 %off to ptr
  ret void
}
