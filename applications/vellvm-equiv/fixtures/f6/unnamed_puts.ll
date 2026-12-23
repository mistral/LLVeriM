@c = private unnamed_addr constant [2 x i8] c"a\00"
@g = global { ptr, [8 x i8] } { ptr @c, [8 x i8] zeroinitializer }
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @g)
  ret i32 7
}
