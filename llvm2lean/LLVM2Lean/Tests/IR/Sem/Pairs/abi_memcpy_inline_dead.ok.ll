; The same copy with llvm.memcpy, whose ranges may be equal (LangRef c46feed:16700): ret 0 where %b
; does not reuse %a's addresses; where it does, the read of the dead %a is unsupported.
define i32 @main() {
  %a = alloca [8 x i8], align 8
  call void @llvm.lifetime.end.p0(ptr %a)
  %b = alloca [8 x i8], align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 false)
  ret i32 0
}
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
