declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %q = getelementptr i8, ptr %p, i64 8
  store i32 7, ptr %q, align 4
  %r = getelementptr i8, ptr %p, i64 12
  store i32 0, ptr %r, align 4
  %v = load i64, ptr %q, align 8
  %w = trunc i64 %v to i32
  ret i32 %w
}
