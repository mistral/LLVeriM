; An integer written over the type-info field of the exception header (32 bytes before the thrown
; value, C++ UB): __cxa_free_exception reads a pointer without provenance (Eh.getPtrField).
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  %h = getelementptr i8, ptr %e, i64 -32
  store i64 7, ptr %h, align 8
  call void @__cxa_free_exception(ptr %e)
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
