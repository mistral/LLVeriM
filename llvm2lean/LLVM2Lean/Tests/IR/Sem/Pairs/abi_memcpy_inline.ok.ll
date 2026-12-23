; llvm.memcpy.inline with equal ranges: defined, a copy of the bytes onto themselves, as LLVM 23.1.6
; reads it (InstCombine erases it as a no-op; llubi runs it), :16760 calling it "equivalent to the
; behavior of llvm.memcpy", which allows equal ranges (:16700).
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %a = alloca [16 x i8], align 16
  store i32 7, ptr %a, align 4
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %a, ptr %a, i64 4, i1 false)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
