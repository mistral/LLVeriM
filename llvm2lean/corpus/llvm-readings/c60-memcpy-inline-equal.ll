; `llvm.memcpy.inline` with equal, non-empty ranges: InstCombine erases the copy, as it does a
; plain `llvm.memcpy` to itself, and llubi runs it.
; CLANG: yes
; LangRef c46feed:16755-16757 against :16760-16761: the ranges may not overlap, but equal
; ranges are allowed for `llvm.memcpy`. Ours: defined (`checkInlineRanges`).
; PASSES: instcombine
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64 immarg, i1 immarg)
define i32 @main() {
  %a = alloca i32, align 4
  store i32 6, ptr %a, align 4
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %a, ptr %a, i64 4, i1 false)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
