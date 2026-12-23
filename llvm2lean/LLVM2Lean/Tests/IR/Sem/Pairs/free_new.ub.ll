; free of memory from operator new is unsupported (docs: library functions, "Allocator family
; mismatches"): C++ leaves open whether the default operator new calls malloc and returns its
; pointer.
declare ptr @_Znwm(i64)
declare void @_ZdlPv(ptr)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  store i32 3, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  call void @free(ptr %p)
  ret i32 %v
}
