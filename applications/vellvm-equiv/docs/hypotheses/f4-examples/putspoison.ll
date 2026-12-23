@s = global [2 x i8] [i8 poison, i8 0]
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}
