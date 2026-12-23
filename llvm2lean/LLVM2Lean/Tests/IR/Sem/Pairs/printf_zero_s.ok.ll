; %-5s: ret 0.
@.fmt = private unnamed_addr constant [6 x i8] c"%-5s\0A\00"
@.s = private unnamed_addr constant [3 x i8] c"ab\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, ptr @.s)
  ret i32 0
}
declare i32 @printf(ptr, ...)
