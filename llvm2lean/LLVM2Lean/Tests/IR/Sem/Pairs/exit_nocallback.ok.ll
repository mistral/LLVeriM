; exit without nocallback runs the handler: exit status 3.
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  call void @exit(i32 3)
  unreachable
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare void @exit(i32)
