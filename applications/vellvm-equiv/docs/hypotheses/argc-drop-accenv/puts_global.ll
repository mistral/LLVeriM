@s = global [3 x i8] c"hi\00"
declare i32 @puts(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}
