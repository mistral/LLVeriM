; memcpy (the C function) from an alloca after lifetime.end: the source object's lifetime has
; ended (C17 6.2.4p2, 7.1.4; Libc.cArea), although the llvm.memcpy intrinsic would read poison.
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 7, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = call ptr @memcpy(ptr %b, ptr %a, i64 4)
  ret i32 0
}
declare ptr @memcpy(ptr, ptr, i64)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
