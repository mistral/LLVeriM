; Over-approximation (one alignment rule; docs: readings of LangRef, "Alignment checked over every
; layout"): an `align 4` argument 4 bytes into a 2-aligned global, 4-aligned at this run's address
; (no poison); the callee's `align 4` load through it is misaligned under some layout, so UB. In
; LLVM it depends on the address the global gets. In a section, so that LLVM keeps the `align 2`.
@g = global [4 x i32] [i32 5, i32 6, i32 7, i32 8], section "s", align 2
define i32 @f(ptr noundef align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %q = getelementptr i8, ptr @g, i64 4
  %r = call i32 @f(ptr %q)
  ret i32 %r
}
