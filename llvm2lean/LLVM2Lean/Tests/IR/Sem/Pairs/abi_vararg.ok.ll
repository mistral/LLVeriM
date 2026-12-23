; An extra argument of a variadic call has no declared parameter to match: its signext is the
; caller's own. printf("%d", 7) prints "7" and returns 1.
@fmt = private constant [3 x i8] c"%d\00"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @fmt, i32 signext 7)
  ret i32 %r
}
