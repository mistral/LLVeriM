; inreg at the call site on the declared parameter of a variadic callee that does not have it
; (LangRef c46feed:1323-1325).
@fmt = private constant [3 x i8] c"%d\00"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr inreg @fmt, i32 signext 7)
  ret i32 %r
}
