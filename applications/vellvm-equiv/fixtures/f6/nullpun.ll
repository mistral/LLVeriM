declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %s = alloca i64, align 8
  %d = alloca ptr, align 8
  %n = alloca ptr, align 8
  store i64 0, ptr %s, align 8
  %z = load ptr, ptr %s, align 8
  store ptr %z, ptr %d, align 8
  store ptr null, ptr %n, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %n, i64 4, i1 false)
  %q = load ptr, ptr %d, align 8
  %c = icmp eq ptr %q, null
  %r = zext i1 %c to i32
  ret i32 %r
}
