; stackrestore: a poison token is `unsupported` (Mem.restoreNotToken): LangRef gives no rule for it.
define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  call void @llvm.stackrestore.p0(ptr poison)
  ret i32 0
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
