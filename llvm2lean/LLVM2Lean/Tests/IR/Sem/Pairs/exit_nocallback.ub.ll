; exit declared nocallback with an exit handler registered: running the handler calls back into
; the module (Callback.beginExit; LangRef `nocallback`).
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  call void @exit(i32 3)
  unreachable
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare void @exit(i32) nocallback
