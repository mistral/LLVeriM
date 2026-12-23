@g = global ptr null
define ptr @id(ptr nofree returned %p) {
  %q = load ptr, ptr @g
  ret ptr %q
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  store ptr %a, ptr @g
  %r = call ptr @id(ptr %a)
  %v = load i32, ptr %r
  ret i32 %v
}
