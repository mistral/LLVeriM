; llvm.memcpy.inline with equal, non-empty ranges: defined, LLVM's reading (docs: readings of
; LangRef, "llvm.memcpy.inline and overlapping ranges") of LangRef's two sentences
; (c46feed:16755-16757 against :16760-16761); InstCombine erases the copy and llubi runs it.
; Returns 6.
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64 immarg, i1 immarg)
define i32 @main() {
  %a = alloca i32, align 4
  store i32 6, ptr %a, align 4
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %a, ptr %a, i64 4, i1 false)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
