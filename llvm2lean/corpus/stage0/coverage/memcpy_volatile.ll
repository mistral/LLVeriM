; Defined: a volatile memcpy runs as the plain one (volatileBulk).
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 7, ptr %a, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 true)
  %v = load i32, ptr %b, align 4
  ret i32 %v
}
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
