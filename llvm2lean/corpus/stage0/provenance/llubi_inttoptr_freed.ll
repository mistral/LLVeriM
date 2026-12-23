; llubi lit test inttoptr_freed.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/inttoptr_freed.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: UB. Ours: unsupported (the last store: a dead resolved block).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %alloc = call ptr @malloc(i64 4)
  %int = ptrtoint ptr %alloc to i64
  %ptr = inttoptr i64 %int to ptr

  store i32 0, ptr %ptr
  call void @free(ptr %ptr)

  ; We cannot access a freed object via wildcard provenance.
  store i32 0, ptr %ptr

  ret void
}

declare ptr @malloc(i64)
declare void @free(ptr)
