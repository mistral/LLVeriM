; llubi lit test inttoptr_multiobj.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/inttoptr_multiobj.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
; llubi: UB. Ours: unsupported (%gep2: gep inbounds from outside the block).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %alloc1 = alloca i32
  %alloc2 = alloca i32

  %addr1 = ptrtoint ptr %alloc1 to i64
  %addr2 = ptrtoint ptr %alloc2 to i64
  %ptrdiff = sub i64 %addr2, %addr1

  %p = inttoptr i64 %addr1 to ptr

  %gep1 = getelementptr i8, ptr %p, i64 %ptrdiff
  %gep2 = getelementptr inbounds i8, ptr %gep1, i64 2

  ; We can access %alloc1, although %gep2 has been resolved to %alloc2.
  store i32 0, ptr %p

  ; Now we cannot access %alloc2 through %gep2, since the wildcard provenance has been resolved to %alloc1.
  store i16 0, ptr %gep2

  ret void
}
