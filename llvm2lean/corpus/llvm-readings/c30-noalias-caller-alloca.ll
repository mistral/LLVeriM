; A defined function's `noalias` result that points into its caller's `alloca`.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @main() {
  %a = alloca i32
  store ptr %a, ptr @gp
  %p = call ptr @f()
  store i32 1, ptr %a
  store i32 2, ptr %p
  %v = load i32, ptr %a
  ret i32 %v
}
