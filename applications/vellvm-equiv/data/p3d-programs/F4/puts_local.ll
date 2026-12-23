; P3d F4: declOk + libArgsOk: puts of two different named globals
@a = private constant [4 x i8] c"one\00"
@b = private constant [4 x i8] c"two\00"
declare i32 @puts(ptr)

define i32 @main() {
  %x = call i32 @puts(ptr @a)
  %y = call i32 @puts(ptr @b)
  ret i32 2
}
