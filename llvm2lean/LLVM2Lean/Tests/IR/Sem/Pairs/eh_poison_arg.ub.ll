; __cxa_free_exception(poison): a poison argument to a C++ runtime function (Eh.exec).
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  call void @__cxa_free_exception(ptr poison)
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
