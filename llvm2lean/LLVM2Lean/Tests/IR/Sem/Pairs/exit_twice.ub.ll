; An exit handler that calls exit: exit processing has begun when main returned, so this second
; exit is UB (C17 7.22.4.4p2; Callback.beginExit).
define void @h(ptr %o) {
  call void @exit(i32 2)
  unreachable
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare void @exit(i32)
