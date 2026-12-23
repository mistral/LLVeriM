; P3d F4: declOk + callX: putchar from libDecls
declare i32 @putchar(i32)

define i32 @main() {
  %a = call i32 @putchar(i32 79)
  %b = call i32 @putchar(i32 75)
  %c = call i32 @putchar(i32 10)
  ret i32 3
}
