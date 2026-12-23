@s = global [3 x i8] c"hi\00"
declare i32 @puts(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  %a = call i32 @puts(ptr @s)
  %b = add i32 %a, 1
  ret i32 %b
}
