; memcpy before lifetime.end: ret 7.
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 7, ptr %a, align 4
  %r = call ptr @memcpy(ptr %b, ptr %a, i64 4)
  call void @llvm.lifetime.end.p0(ptr %a)
  %x = load i32, ptr %b, align 4
  ret i32 %x
}
declare ptr @memcpy(ptr, ptr, i64)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
