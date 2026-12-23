; A defined function's `noalias` result that points into an `alloca` of a frame further up, which
; the caller received as an argument.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @mid(ptr %x) noinline {
  %p = call ptr @f()
  store i32 1, ptr %x
  store i32 2, ptr %p
  %v = load i32, ptr %x
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store ptr %a, ptr @gp
  %v = call i32 @mid(ptr %a)
  ret i32 %v
}
