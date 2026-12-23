define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @f(ptr initializes((0, 4)) %p, ptr %q) {
  %v = load i32, ptr %p
  %w = load i32, ptr %q
  store i32 0, ptr %p
  ret i32 %w
}
define i32 @main() {
  %a = alloca i32
  store i32 5, ptr %a
  %w = call i32 @f(ptr %a, ptr %a)
  %r = call i32 @use(i32 %w)
  ret i32 %r
}
