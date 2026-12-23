declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %x = alloca i32, align 4
  %y = alloca i32, align 4
  %s = alloca ptr, align 8
  %d = alloca ptr, align 8
  store ptr %x, ptr %s, align 8
  store ptr %y, ptr %d, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)
  %q = load ptr, ptr %d, align 8
  %a = ptrtoint ptr %q to i64
  %b = ptrtoint ptr %y to i64
  %c = xor i64 %a, %b
  %e = icmp ult i64 %c, 4294967296
  %r = zext i1 %e to i32
  ret i32 %r
}
