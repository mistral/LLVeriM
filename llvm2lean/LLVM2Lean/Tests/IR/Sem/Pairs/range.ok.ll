; range: 9 is inside [0, 10).
define i32 @f(i32 range(i32 0, 10) noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 9)
  ret i32 %r
}
