; Defined: llvm.prefetch has no effect, even on a null address.
define i32 @main() {
  call void @llvm.prefetch.p0(ptr null, i32 0, i32 3, i32 1)
  ret i32 0
}
declare void @llvm.prefetch.p0(ptr, i32, i32, i32)
