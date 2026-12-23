; writeonly: a store through the parameter; main reads it back.
define i32 @f(ptr writeonly %p) {
  store i32 3, ptr %p
  ret i32 1
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
