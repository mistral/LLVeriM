; Over-approximation (docs: readings of LangRef, "Alignment checked over every layout"): an
; 8-aligned load from a block that is only guaranteed 4-aligned is misaligned under some layout,
; so UB in every run.
define i32 @main() {
  %a = alloca [2 x i32], align 4
  store i64 7, ptr %a, align 4
  %v = load i64, ptr %a, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
