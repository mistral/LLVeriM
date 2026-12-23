; printf: a length modifier with %f (other than l and L) is UB (C11 7.21.6.1p7).
@.fmt = private unnamed_addr constant [5 x i8] c"%hf\0A\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, double 1.5)
  ret i32 0
}
declare i32 @printf(ptr, ...)
