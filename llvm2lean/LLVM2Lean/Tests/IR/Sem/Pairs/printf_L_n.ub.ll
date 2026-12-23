; printf: `L` with %n is UB (C11 7.21.6.1p7).
@.fmt = private unnamed_addr constant [7 x i8] c"ab%Ln\0A\00"
define i32 @main() {
  %c = alloca i32, align 4
  store i32 0, ptr %c, align 4
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, ptr %c)
  %n = load i32, ptr %c, align 4
  ret i32 %n
}
declare i32 @printf(ptr, ...)
