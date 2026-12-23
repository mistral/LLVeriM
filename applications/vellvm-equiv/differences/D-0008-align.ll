@c = constant i32 5

define i32 @main(i32 %argc, ptr %argv) {
  store i32 0, ptr @c, align 4
  %v = load i32, ptr @c, align 4
  ret i32 %v
}
