define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i24, i32 2
  %q = getelementptr i24, ptr %p, i64 1
  store i24 7, ptr %q
  %v = load i24, ptr %q
  %r = zext i24 %v to i32
  ret i32 %r
}
