@g = global i24 0

define i32 @main() {
  %p = getelementptr i8, ptr @g, i64 3
  store i8 7, ptr %p
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r
}
