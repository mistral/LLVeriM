; operator delete on memory from operator new[] is unsupported (the default
; operator new[] returns operator new's block: two readings of operator delete's precondition; docs:
; library functions, "Allocator family mismatches").
declare ptr @_Znam(i64)
declare void @_ZdlPv(ptr)
declare void @_ZdaPv(ptr)
define i32 @main() {
  %p = call ptr @_Znam(i64 8)
  store i32 3, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  call void @_ZdlPv(ptr %p)
  ret i32 %v
}
