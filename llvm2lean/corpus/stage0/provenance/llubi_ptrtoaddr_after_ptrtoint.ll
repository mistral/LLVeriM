; llubi lit test ptrtoaddr_after_ptrtoint.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/ptrtoaddr_after_ptrtoint.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: ret 0. Ours: unsupported (ptrtoaddr does not contribute).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %p = alloca i32
  %i = ptrtoint ptr %p to i64
  %a = ptrtoaddr ptr %p to i64
  %p2 = inttoptr i64 %a to ptr
  store i32 0, ptr %p2
  ret void
}

