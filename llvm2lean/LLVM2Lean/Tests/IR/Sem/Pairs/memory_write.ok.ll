; memory(write): @f only writes the global; main reads it back.
@g = global i32 7
define i32 @f() memory(write) {
  store i32 9, ptr @g
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f()
  %v = load i32, ptr @g
  ret i32 %v
}
