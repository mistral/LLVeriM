define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4
  %q = getelementptr i32, ptr %p, i64 0
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
