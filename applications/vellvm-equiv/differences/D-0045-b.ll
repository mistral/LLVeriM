; D-0045-b: a pointer whose address wrapped past 2^64 (same bits as %x), copied by llvm.memcpy over the bytes of %x itself, then a load through it.
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %w1 = getelementptr i8, ptr %x, i64 -9223372036854775808
  %w = getelementptr i8, ptr %w1, i64 -9223372036854775808
  %s = alloca ptr, align 8
  %d = alloca ptr, align 8
  store ptr %w, ptr %s, align 8
  store ptr %x, ptr %d, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)
  %q = load ptr, ptr %d, align 8
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
