define i32 @f(i32 noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %p = add nsw i32 2147483647, 1
  %r = call i32 @f(i32 %p)
  ret i32 0
}
