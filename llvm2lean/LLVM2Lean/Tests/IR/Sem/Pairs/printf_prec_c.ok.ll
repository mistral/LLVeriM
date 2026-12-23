; %2c: ret 0.
@.fmt = private unnamed_addr constant [5 x i8] c"%2c\0A\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i32 65)
  ret i32 0
}
declare i32 @printf(ptr, ...)
