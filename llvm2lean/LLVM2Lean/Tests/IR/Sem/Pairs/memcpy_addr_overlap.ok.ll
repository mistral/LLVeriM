; The same copy from offset 0: the two ranges start at the same address, which memcpy allows
; (equal or disjoint, LangRef): ret 0 where %b does not reuse %a's addresses; where it does, the
; read of the dead %a is unsupported.
define i32 @main() {
  %a = alloca [8 x i8], align 8
  call void @llvm.lifetime.end.p0(ptr %a)
  %b = alloca [8 x i8], align 8
  %src = getelementptr i8, ptr %a, i64 0
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %src, i64 4, i1 false)
  ret i32 0
}
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
