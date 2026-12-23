; __cxa_begin_catch of an exception that was never thrown (Eh.thrownType).
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  %c = call ptr @__cxa_begin_catch(ptr %e)
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare ptr @__cxa_begin_catch(ptr)
