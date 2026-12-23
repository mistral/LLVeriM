; llvm.memcpy.inline with ranges that overlap from different start addresses: they "are not allowed
; to overlap" (LangRef c46feed:16755), and llvm.memcpy's "must either be equal or non-overlapping"
; (:16700) excludes them too.
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %a = alloca [16 x i8], align 16
  store i32 7, ptr %a, align 4
  %b = getelementptr i8, ptr %a, i64 2
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 false)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
