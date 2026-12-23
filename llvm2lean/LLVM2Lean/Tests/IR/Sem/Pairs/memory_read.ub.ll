; memory(read): @f writes a global.
@g = global i32 7
define i32 @f() memory(read) {
  store i32 1, ptr @g
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f()
  %v = load i32, ptr @g
  ret i32 %v
}
