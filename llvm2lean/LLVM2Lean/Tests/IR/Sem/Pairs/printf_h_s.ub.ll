; printf: a length modifier with %s (other than l) is UB (C11 7.21.6.1p7).
@.fmt = private unnamed_addr constant [5 x i8] c"%hs\0A\00"
@.s = private unnamed_addr constant [3 x i8] c"ab\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, ptr @.s)
  ret i32 0
}
declare i32 @printf(ptr, ...)
