; initializes: @f stores the range before loading it.
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @f(ptr initializes((0, 4)) %p) {
  store i32 3, ptr %p
  %v = load i32, ptr %p
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 5, ptr %a
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
