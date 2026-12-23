; Control of calls/p1_puts.ll: puts through a readonly parameter (p1_puts: writeonly).
declare i32 @puts(ptr)
define i32 @f(ptr readonly %p) {
  %n = call i32 @puts(ptr %p)
  ret i32 0
}
define i32 @main() {
  %a = alloca [4 x i8], align 4
  store i32 6513249, ptr %a
  %n = call i32 @f(ptr %a)
  ret i32 %n
}
