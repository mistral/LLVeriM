; A call through a null pointer: UB, LLVM's reading (docs: readings of LangRef,
; "Calls through a null pointer"): LangRef states no consequence, but LLVM 23.1.6's InstCombine
; makes the call unreachable; llubi reports UB too.
define i32 @main() {
  %f = getelementptr i8, ptr null, i64 0
  %r = call i32 %f()
  ret i32 %r
}
