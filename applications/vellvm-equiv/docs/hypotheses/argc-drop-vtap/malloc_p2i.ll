declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 16)
  %q = call ptr @malloc(i64 16)
  %n = ptrtoint ptr %p to i64
  %m = ptrtoint ptr %q to i64
  %d = sub i64 %m, %n
  store i32 %argc, ptr %q, align 4
  call void @free(ptr %p)
  call void @free(ptr %q)
  %t = trunc i64 %d to i32
  ret i32 %t
}
