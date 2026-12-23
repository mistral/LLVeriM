; realloc of an alloca: not a pointer malloc returned (Mem.realloc).
define i32 @main() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %q = call ptr @realloc(ptr %p, i64 8)
  ret i32 0
}
declare ptr @realloc(ptr, i64)
