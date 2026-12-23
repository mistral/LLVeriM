; a declaration outside F4's library heads.
; main registers @h with __cxa_atexit and returns 0; LLVM2Lean runs @h at exit (prints "a").
@a = private constant [2 x i8] c"a\00"
@__dso_handle = external hidden global i8
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare i32 @puts(ptr)
define void @h(ptr %s) {
  %r = call i32 @puts(ptr %s)
  ret void
}
define i32 @main() {
  %1 = call i32 @__cxa_atexit(ptr @h, ptr @a, ptr @__dso_handle)
  ret i32 0
}
