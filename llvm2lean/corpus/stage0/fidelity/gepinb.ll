define i32 @main() {
  %p = alloca [2 x i32]
  %q = getelementptr inbounds i32, ptr %p, i64 5
  %r = getelementptr inbounds i32, ptr %q, i64 -5
  store i32 3, ptr %r
  %v = load i32, ptr %r
  ret i32 %v
}
