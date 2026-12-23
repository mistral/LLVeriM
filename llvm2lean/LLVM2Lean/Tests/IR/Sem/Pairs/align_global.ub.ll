; Over-approximation (alignment over every layout): an 8-aligned load from a global declared 4-aligned.
@g = global [2 x i32] [i32 7, i32 0], align 4
define i32 @main() {
  %v = load i64, ptr @g, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
