; P2.4f4-decltype: puts and putchar declared at their C prototypes and not called.
declare i32 @puts(ptr)
declare i32 @putchar(i32)
define i32 @main() {
  ret i32 0
}
