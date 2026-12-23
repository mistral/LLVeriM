; memory(none) on a call site, met with the callee's attributes: the callee reads a global.
@g = global i32 7
define i32 @f() {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f() memory(none)
  ret i32 %r
}
