; UB: an assume align bundle with a poison offset (assumeAlignExec).
define i32 @main() {
  %x = alloca i32, align 4
  call void @llvm.assume(i1 true) ["align"(ptr %x, i64 16, i64 poison)]
  ret i32 0
}
declare void @llvm.assume(i1)
