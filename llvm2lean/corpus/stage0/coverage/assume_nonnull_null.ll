; UB: a "nonnull" assume bundle on the null pointer (assumeNonnull).
define i32 @main() {
  call void @llvm.assume(i1 true) ["nonnull"(ptr null)]
  ret i32 0
}
declare void @llvm.assume(i1)
