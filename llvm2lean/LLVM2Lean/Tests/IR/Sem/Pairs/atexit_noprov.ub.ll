; An exit handler without provenance (inttoptr) at a nonzero address: unsupported (Callback.exitStep).
define void @h(ptr %o) {
  ret void
}
define i32 @main() {
  %t = inttoptr i64 8 to ptr
  %r = call i32 @__cxa_atexit(ptr %t, ptr null, ptr null)
  ret i32 0
}
declare i32 @__cxa_atexit(ptr, ptr, ptr)
