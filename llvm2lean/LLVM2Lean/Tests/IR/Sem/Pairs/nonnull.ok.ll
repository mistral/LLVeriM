; nonnull: a pointer to an alloca.
define i32 @f(ptr nonnull noundef %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca i32
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
