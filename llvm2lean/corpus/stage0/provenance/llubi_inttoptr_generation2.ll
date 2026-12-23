; llubi lit test inttoptr_generation2.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/inttoptr_generation2.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: UB. Ours: unsupported (inttoptr of a constant).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  ; Assume the pointer address is 8.
  %alloc = alloca i32
  %alloc2 = alloca i32
  ; We expose the provenance of another object so that the slow path is hitted.
  %tmp = ptrtoint ptr %alloc2 to i64
  %ptr1 = inttoptr i64 8 to ptr
  %int = ptrtoint ptr %alloc to i64
  %ptr2 = inttoptr i64 %int to ptr
  %ptr3 = inttoptr i64 8 to ptr

  ; We can access the wildcard pointer through exposed provenances.
  store i32 0, ptr %ptr2
  ; We can access the wildcard pointer through exposed provenances, even if there are no dependencies.
  store i32 0, ptr %ptr3
  ; We cannot access the pointer created before any provenance is exposed.
  store i32 0, ptr %ptr1

  ret void
}
