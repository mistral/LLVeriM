declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %a = ptrtoint ptr %p to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %p, i64 %n
  call void @free(ptr %z)
  ret i32 3
}
