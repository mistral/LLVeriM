define i32 @d(i32 %x, i32 %y) {
  %q = sdiv i32 %x, %y
  ret i32 %q
}
define i32 @main() {
  %a = call i32 @d(i32 12, i32 3)
  %z = sub i32 %a, 4
  %b = call i32 @d(i32 7, i32 %z)
  ret i32 %b
}
