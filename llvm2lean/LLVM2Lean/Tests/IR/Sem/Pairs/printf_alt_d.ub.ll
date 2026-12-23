; printf: `#` with %d is UB (C11 7.21.6.1p6).
@.fmt = private unnamed_addr constant [5 x i8] c"%#d\0A\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i32 5)
  ret i32 0
}
declare i32 @printf(ptr, ...)
