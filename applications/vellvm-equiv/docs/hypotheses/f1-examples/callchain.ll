define i32 @g(i32 %x) {
  %y = mul i32 %x, 3
  ret i32 %y
}
define i32 @f(i32 %x) {
  %a = call i32 @g(i32 %x)
  %b = add i32 %a, 1
  ret i32 %b
}
define i32 @main() {
  %r = call i32 @f(i32 4)
  %s = call i32 @g(i32 %r)
  ret i32 %s
}
