; An address aligned down to 16 through LangRef's expansion of `llvm.ptrmask` (`ptrtoint`, `and`,
; `sub`, `getelementptr`), in an `alloca` aligned to 4, then a store and a load through it.
; InferAlignment gives the accesses `align 4`, the block's (`c73-align-down-gep.infer-alignment.ll`),
; as does `-O2`; no pass turns the expansion into `llvm.ptrmask` or raises the alignment beyond
; the block's, so the alignment `opt` states holds in every placement of the block.
; CLANG: no
; LangRef c46feed:27947-27953: the expansion. Ours: defined, the accesses aligned to the block's 4.
; PASSES: infer-alignment
define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %intptr = ptrtoint ptr %p to i64
  %masked = and i64 %intptr, -16
  %diff = sub i64 %masked, %intptr
  %q = getelementptr i8, ptr %p, i64 %diff
  call void @sink(ptr %a)
  store i32 7, ptr %q, align 1
  call void @sink(ptr %a)
  %v = load i32, ptr %q, align 1
  ret i32 %v
}
@keep = global ptr null
define void @sink(ptr %x) noinline {
  store ptr %x, ptr @keep
  ret void
}
