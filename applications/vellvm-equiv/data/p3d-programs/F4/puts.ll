; P3d F4: declOk + libArgsOk: puts of a directly named NUL-terminated global
@msg = private constant [3 x i8] c"hi\00"
declare i32 @puts(ptr)

define i32 @main() {
  %r = call i32 @puts(ptr @msg)
  ret i32 0
}
