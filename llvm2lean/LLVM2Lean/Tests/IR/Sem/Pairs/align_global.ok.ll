; Alignment over every layout: the global is declared 8-aligned.
@g = global [2 x i32] [i32 7, i32 0], align 8
define i32 @main() {
  %v = load i64, ptr @g, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
