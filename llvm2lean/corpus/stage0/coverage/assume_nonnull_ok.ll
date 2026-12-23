; Defined: a "nonnull" assume bundle on an alloca.
define i32 @main() {
  %x = alloca i32, align 4
  call void @llvm.assume(i1 true) ["nonnull"(ptr %x)]
  ret i32 0
}
declare void @llvm.assume(i1)
