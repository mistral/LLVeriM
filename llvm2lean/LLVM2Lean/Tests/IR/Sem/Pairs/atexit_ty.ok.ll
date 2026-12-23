; An exit handler of type void (ptr): ret 0.
define i32 @f(i32 %x) {
  ret i32 %x
}
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
