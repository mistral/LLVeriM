@a = global [2 x i32] [i32 1, i32 2]
@b = global i8 5

define i32 @main() {
  %q = getelementptr inbounds [2 x i32], ptr @a, i64 0, i64 1
  %x = load i32, ptr %q, align 4
  %y = load i8, ptr @b, align 1
  %z = zext i8 %y to i32
  %r = add i32 %x, %z
  ret i32 %r
}
