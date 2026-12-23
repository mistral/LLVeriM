; Defined: a volatile memset runs as the plain one (volatileBulk).
define i32 @main() {
  %a = alloca i32, align 4
  call void @llvm.memset.p0.i64(ptr %a, i8 1, i64 4, i1 true)
  %v = load i32, ptr %a, align 4
  %r = and i32 %v, 255
  ret i32 %r
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
