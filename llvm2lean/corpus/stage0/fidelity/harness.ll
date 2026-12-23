; Harness shape: print the frozen value, return a value that is poison iff the result is.
@.f = private constant [6 x i8] c"%lld\0A\00"
declare i32 @printf(ptr, ...)
define i64 @test(i64 %x) {
  %a = add nsw i64 %x, 1
  ret i64 %a
}
define i32 @main() {
  %r = call i64 @test(i64 ARG)
  %f = freeze i64 %r
  %c = call i32 (ptr, ...) @printf(ptr @.f, i64 %f)
  %z = xor i64 %r, %r
  %t = trunc i64 %z to i32
  ret i32 %t
}
