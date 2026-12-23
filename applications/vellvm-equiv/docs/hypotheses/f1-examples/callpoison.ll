define i32 @p(i32 %x) {
  %a = add nsw i32 %x, 1
  ret i32 %a
}
define i32 @main() {
  %r = call i32 @p(i32 2147483647)
  %s = mul i32 %r, 2
  ret i32 %s
}
