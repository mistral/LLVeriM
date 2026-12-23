; Control of calls/t11.ll: @f stores its initializes range before strlen reads it.
declare i64 @strlen(ptr)
define i64 @f(ptr initializes((0, 4)) %p) {
  store i32 6513249, ptr %p
  %n = call i64 @strlen(ptr %p)
  ret i64 %n
}
define i32 @main() {
  %a = alloca [4 x i8], align 4
  store i32 0, ptr %a
  %n = call i64 @f(ptr %a)
  %r = trunc i64 %n to i32
  ret i32 %r
}
