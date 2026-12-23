; UB: an assume align bundle on a misaligned provenance-less pointer (assumeAlignExec).
define i32 @main() {
  %p = inttoptr i64 4100 to ptr
  call void @llvm.assume(i1 true) ["align"(ptr %p, i64 16)]
  ret i32 0
}
declare void @llvm.assume(i1)
