declare i32 @puts(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  %s = load ptr, ptr %argv, align 8
  %r = call i32 @puts(ptr %s)
  ret i32 0
}
