declare i32 @puts(ptr)
define i32 @f(ptr writeonly %p) {
  %n = call i32 @puts(ptr %p)
  ret i32 0
}
define i32 @main() {
  %a = alloca [4 x i8], align 4
  store i32 6513249, ptr %a
  %n = call i32 @f(ptr %a)
  ret i32 %n
}
