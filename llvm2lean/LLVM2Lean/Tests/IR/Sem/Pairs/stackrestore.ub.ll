; stackrestore: restoring the token a returned callee saved (not live in the current frame) is
; `unsupported` (Mem.restoreNotLive): LangRef gives no rule for it.
define ptr @g() {
  %sp = call ptr @llvm.stacksave.p0()
  ret ptr %sp
}
define i32 @main() {
  %sp = call ptr @g()
  call void @llvm.stackrestore.p0(ptr %sp)
  ret i32 0
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
