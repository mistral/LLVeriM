declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 0)
  call void @free(ptr %p)
  ret i32 0
}
