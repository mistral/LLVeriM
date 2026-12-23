define i32 @main(i32 %argc, ptr %argv) {
  %x0 = alloca i8, align 1
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %v = load i32, ptr %p, align 8
  ret i32 %v
}
