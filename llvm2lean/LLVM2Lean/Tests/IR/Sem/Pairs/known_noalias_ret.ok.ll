; Control: the same function without noalias on its return value.
@g = global i32 0
define ptr @f() {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
