define i32 @main() {
entry:
  %p = alloca [2 x i32]
  %q = getelementptr i32, ptr %p, i64 5
  store i32 1, ptr %q
  ret i32 0
}
