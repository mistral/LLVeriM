; store to an alloca that a stackrestore popped: UB, a stack object outside its lifetime.
define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.stackrestore.p0(ptr %sp)
  store i32 3, ptr %a, align 4
  ret i32 0
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.lifetime.start.p0(ptr)
