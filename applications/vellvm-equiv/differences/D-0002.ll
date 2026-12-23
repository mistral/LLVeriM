@a = global i8 1
@b = global i32 7, align 16

define i32 @main(i32 %argc, ptr %argv) {
  %v = load i32, ptr @b, align 16
  ret i32 %v
}
