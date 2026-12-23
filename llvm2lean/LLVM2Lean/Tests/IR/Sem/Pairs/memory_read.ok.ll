; memory(read): @f only reads the global.
@g = global i32 7
define i32 @f() memory(read) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
