; lifetime.start of an alloca that a stackrestore popped is `unsupported` (Mem.startRestored):
; LangRef gives no rule for starting a popped object again.
define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  %a = alloca i32, align 4
  call void @llvm.stackrestore.p0(ptr %sp)
  call void @llvm.lifetime.start.p0(ptr %a)
  ret i32 0
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.lifetime.start.p0(ptr)
