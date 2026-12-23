@c = constant i32 7

define i32 @main(i32 %argc, ptr %argv) {
  %v = load i32, ptr @c, align 4
  %r = add i32 %v, %argc
  ret i32 %r
}
