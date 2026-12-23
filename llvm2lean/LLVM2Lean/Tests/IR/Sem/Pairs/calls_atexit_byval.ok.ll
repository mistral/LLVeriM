; Control of calls/atexit_byval.ll: the exit handler takes the pointer itself, not by value.
@g = global i32 7
@__dso_handle = external hidden global i8
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare i32 @putchar(i32)
define void @h(ptr %p) {
  %v = load i32, ptr %p, align 4
  %c = add i32 %v, 60
  %r = call i32 @putchar(i32 %c)
  ret void
}
define i32 @main() {
  %r = call i32 @__cxa_atexit(ptr @h, ptr @g, ptr @__dso_handle)
  ret i32 0
}
