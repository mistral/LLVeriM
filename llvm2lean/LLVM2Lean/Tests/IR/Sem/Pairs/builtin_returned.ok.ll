; putchar(65) returns 65, its argument: ret 65, prints A.
define i32 @main() {
  %r = call i32 @putchar(i32 65)
  ret i32 %r
}
declare i32 @putchar(i32 returned)
