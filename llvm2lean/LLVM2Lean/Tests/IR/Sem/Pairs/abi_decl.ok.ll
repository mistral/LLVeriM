; zeroext on the declaration's parameter and at the call site: putchar('A') returns 65.
declare i32 @putchar(i32 zeroext)
define i32 @main() {
  %r = call i32 @putchar(i32 zeroext 65)
  ret i32 %r
}
