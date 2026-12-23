; Allocator families: operator new[] paired with operator delete[].
declare ptr @_Znam(i64)
declare void @_ZdlPv(ptr)
declare void @_ZdaPv(ptr)
define i32 @main() {
  %p = call ptr @_Znam(i64 8)
  store i32 3, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  call void @_ZdaPv(ptr %p)
  ret i32 %v
}
