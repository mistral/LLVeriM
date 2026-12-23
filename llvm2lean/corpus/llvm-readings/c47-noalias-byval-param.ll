; A defined function's `noalias` result that points into its caller's own `byval` parameter.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define noalias ptr @h() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @f(ptr byval(i32) align 4 %x) noinline {
  store ptr %x, ptr @gp
  %p = call ptr @h()
  store i32 1, ptr %x
  store i32 2, ptr %p
  %v = load i32, ptr %x
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}
