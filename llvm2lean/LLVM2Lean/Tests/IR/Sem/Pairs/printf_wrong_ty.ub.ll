; printf: an i64 for %d (int) is UB (C11 7.21.6.1p9); llubi prints its low bits.
@.fmt = private unnamed_addr constant [4 x i8] c"%d\0A\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i64 5)
  ret i32 0
}
declare i32 @printf(ptr, ...)
