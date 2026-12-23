; __cxa_free_exception of a malloc'd block: not an exception object (Eh.excBlock).
define i32 @main() {
  %e = call ptr @malloc(i64 4)
  call void @__cxa_free_exception(ptr %e)
  ret i32 0
}
declare ptr @malloc(i64)
declare void @__cxa_free_exception(ptr)
