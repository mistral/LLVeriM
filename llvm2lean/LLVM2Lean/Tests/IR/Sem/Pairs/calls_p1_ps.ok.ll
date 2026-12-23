; Control of calls/p1_ps.ll: printf("%s") from a function without memory(none).
@fmt = private constant [3 x i8] c"%s\00"
declare i32 @printf(ptr, ...)
define i32 @f(ptr %p) {
  %n = call i32 (ptr, ...) @printf(ptr @fmt, ptr %p)
  ret i32 %n
}
define i32 @main() {
  %a = alloca [4 x i8], align 4
  store i32 6513249, ptr %a
  %n = call i32 @f(ptr %a)
  ret i32 %n
}
