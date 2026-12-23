@.f = private constant [6 x i8] c"%lld\0A\00"
declare i32 @printf(ptr, ...)
define i64 @test() {
  %a = add nsw i64 9223372036854775807, 1
  ret i64 %a
}
define i32 @main() {
  %r = call i64 @test()
  %f = freeze i64 %r
  %c = call i32 (ptr, ...) @printf(ptr @.f, i64 %r)
  ret i32 0
}
