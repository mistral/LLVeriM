; readonly: a load through the parameter, and a store to the same memory through another one.
define i32 @f(ptr readonly %p, ptr %q) {
  %v = load i32, ptr %p
  store i32 1, ptr %q
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a, ptr %a)
  %v = load i32, ptr %a
  %s = add i32 %r, %v
  ret i32 %s
}
