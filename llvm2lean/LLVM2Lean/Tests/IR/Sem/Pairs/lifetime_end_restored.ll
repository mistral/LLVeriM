; lifetime.end of an alloca that a stackrestore popped: a no-op on a dead alloca (LangRef), ret 7.
define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.stackrestore.p0(ptr %sp)
  call void @llvm.lifetime.end.p0(ptr %a)
  ret i32 7
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
