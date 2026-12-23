; Control of calls/p1_pn.ll: printf("%n") through a parameter that is not readonly: stores 0.
@fmt = private constant [3 x i8] c"%n\00"
declare i32 @printf(ptr, ...)
define i32 @f(ptr %p) {
  %n = call i32 (ptr, ...) @printf(ptr @fmt, ptr %p)
  ret i32 0
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a
  %n = call i32 @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
