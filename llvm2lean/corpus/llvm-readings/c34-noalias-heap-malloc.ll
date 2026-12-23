; A defined function's `noalias` result that points into a heap block the caller made with a
; `malloc` call it sees.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
declare ptr @malloc(i64)
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp
  %p = call ptr @f()
  store i32 1, ptr %m
  store i32 2, ptr %p
  %v = load i32, ptr %m
  ret i32 %v
}
