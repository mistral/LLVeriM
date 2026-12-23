; An exit handler of type i32 (i32): the runtime calls it as void (ptr), target-specific: unsupported (Callback.exitStep; LangRef `call`).
define i32 @f(i32 %x) {
  ret i32 %x
}
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @f, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
