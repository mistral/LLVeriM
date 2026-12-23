define i64 @nanbits() {
entry:
  %n = fdiv double 0.0, 0.0
  %b = bitcast double %n to i64
  ret i64 %b
}
@.s = private constant [6 x i8] c"%lld\0A\00"
declare i32 @printf(ptr, ...)
define i32 @main() {
entry:
  %b = call i64 @nanbits()
  %s = lshr i64 %b, 63
  %c = call i32 (ptr, ...) @printf(ptr @.s, i64 %b)
  %t = trunc i64 %s to i32
  ret i32 %t
}
