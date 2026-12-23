define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %w1 = getelementptr i8, ptr %x, i64 -9223372036854775808
  %w = getelementptr i8, ptr %w1, i64 9223372036854775807
  %w2 = getelementptr i8, ptr %w, i64 1
  %v = load i32, ptr %w2, align 4
  ret i32 %v
}
