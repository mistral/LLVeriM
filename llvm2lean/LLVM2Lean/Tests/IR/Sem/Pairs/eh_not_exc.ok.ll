; __cxa_free_exception of an exception never thrown: ret 0.
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  call void @__cxa_free_exception(ptr %e)
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
