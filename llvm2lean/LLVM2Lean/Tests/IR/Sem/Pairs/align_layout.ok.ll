; Alignment over every layout: the block is 8-aligned.
define i32 @main() {
  %a = alloca [2 x i32], align 8
  store i64 7, ptr %a, align 4
  %v = load i64, ptr %a, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
