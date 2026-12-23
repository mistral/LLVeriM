; The same integer written over the thrown value instead: ret 0.
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 8)
  %h = getelementptr i8, ptr %e, i64 0
  store i64 7, ptr %h, align 8
  call void @__cxa_free_exception(ptr %e)
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
