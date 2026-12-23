; realloc of null is malloc: ret 0.
define i32 @main() {
  %q = call ptr @realloc(ptr null, i64 8)
  ret i32 0
}
declare ptr @realloc(ptr, i64)
