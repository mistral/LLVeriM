; An exit handler that is a void (ptr) function: ret 0.
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %t = inttoptr i64 8 to ptr
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
