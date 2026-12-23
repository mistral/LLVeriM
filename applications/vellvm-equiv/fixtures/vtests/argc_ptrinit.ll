@g = global i32 7
@p = global ptr @g

define i32 @main(i32 %argc, ptr %argv) {
  %v = load i32, ptr @g, align 4
  %r = add i32 %v, %argc
  ret i32 %r
}
