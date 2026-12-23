; printf: a precision with %c is UB (C11 7.21.6.1p4).
@.fmt = private unnamed_addr constant [6 x i8] c"%.2c\0A\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i32 65)
  ret i32 0
}
declare i32 @printf(ptr, ...)
