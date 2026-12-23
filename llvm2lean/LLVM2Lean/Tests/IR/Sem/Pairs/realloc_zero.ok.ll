; realloc to 8 bytes keeps the first 4: ret 5.
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 5, ptr %p, align 4
  %q = call ptr @realloc(ptr %p, i64 8)
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
