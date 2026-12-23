; lifetime.start of the alloca before the stackrestore frees it: ret 3.
define i32 @main() {
  %sp = call ptr @llvm.stacksave.p0()
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 3, ptr %a, align 4
  %x = load i32, ptr %a, align 4
  call void @llvm.stackrestore.p0(ptr %sp)
  ret i32 %x
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.lifetime.start.p0(ptr)
