; A `nosync` function calls built-ins whose declarations are not `nosync`: defined, since a
; built-in runs in the one thread of the program and has no other thread to synchronize with.
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @puts(ptr)
@s = private constant [3 x i8] c"hi\00"
define void @f() nosync {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  %n = call i32 @puts(ptr @s)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
