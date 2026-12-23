; llubi lit test ptrtoaddr.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/ptrtoaddr.ll, re-targeted to x86-64 Linux. Its point, an
; address space whose address (32 bits) is narrower than its pointer (64 bits), has no
; counterpart there (no x86-64 address space has an address narrower than its pointer), so this
; copy keeps the rest in address space 0: ptrtoint and ptrtoaddr of a pointer made by inttoptr
; from a constant (nullary provenance) give back its address, scalar and vector.
; llubi: ret 0. Ours: ret 0.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @main() {
  %wide1 = inttoptr i64 4294967301 to ptr
  %repr1 = ptrtoint ptr %wide1 to i64
  %addr1 = ptrtoaddr ptr %wide1 to i64

  %wide2 = inttoptr <2 x i64> <i64 4294967301, i64 4294967303> to <2 x ptr>
  %repr2 = ptrtoint <2 x ptr> %wide2 to <2 x i64>
  %addr2 = ptrtoaddr <2 x ptr> %wide2 to <2 x i64>

  ret void
}
