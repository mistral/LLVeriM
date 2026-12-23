; memory(none): reading a constant global is always allowed ("to read global constants").
@g = constant i32 7
define i32 @f() memory(none) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
