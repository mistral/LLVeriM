; llubi lit test attribute_dereferenceable_ub_nullary_provenance.ll (llvm/test/tools/llubi at llvmorg-23.1.3; corpus/stage1/upstream),
; expanded as corpus/stage1/expanded/attribute_dereferenceable_ub_nullary_provenance.r1.ll, re-targeted to x86-64 Linux: the data layout and
; triple of x86-64 Linux replace its own layout; the body is unchanged.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @callee(ptr dereferenceable_or_null(4) %x) {
  ret void
}

define void @main() {
  %ptr_storage = alloca i64
  %p = load ptr, ptr %ptr_storage
  call void @callee(ptr %p)
  ret void
}
