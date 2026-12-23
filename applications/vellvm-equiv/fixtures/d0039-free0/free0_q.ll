declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  store i32 7, ptr %q, align 4
  %z = getelementptr i8, ptr %q, i64 -56
  call void @free(ptr %z)
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
