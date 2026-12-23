@.s = private constant [4 x i8] c"%d\0A\00"
declare i32 @printf(ptr, ...)
define i32 @main() {
entry:
  %c = call i32 (ptr, ...) @printf(ptr @.s, i32 7)
  ret i32 3
}
