define i32 @f() {
  %x = freeze i32 poison
  %y = and i32 %x, 7
  ret i32 %y
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
