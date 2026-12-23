; main reads the first character of argv[0].
define i32 @main(i32 %argc, ptr %argv) {
  %a0 = load ptr, ptr %argv
  %c = load i8, ptr %a0
  %r = zext i8 %c to i32
  ret i32 %r
}
