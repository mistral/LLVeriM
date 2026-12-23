@s = global [3 x i8] c"abc"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}
