; F34-probe: an uninitialised byte passed to putchar.
declare i32 @putchar(i32)
define i32 @main() {
  %x = alloca i32, align 4
  %v = load i32, ptr %x, align 4
  %u = call i32 @putchar(i32 %v)
  ret i32 0
}
