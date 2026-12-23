; A read by a function whose memory(...) is none: UB, LLVM's reading (docs: readings of LangRef,
; "Reads under a memory(...) right none"): LangRef gives the read no consequence
; (c46feed:2341-2342), but LLVM 23.1.6's EarlyCSE merges the two calls across the store (llubi
; returns 2; after early-cse, 0).
@g = global i32 0
define i32 @rd() noinline memory(none) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  store i32 5, ptr @g
  %a = call i32 @rd()
  store i32 7, ptr @g
  %b = call i32 @rd()
  %s = sub i32 %b, %a
  ret i32 %s
}
