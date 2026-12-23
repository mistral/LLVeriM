; An exit handler that returns: ret 0.
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare void @exit(i32)
