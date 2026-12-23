; A defined function's `noalias` result that points into a heap block the callee made and stored in
; a global, which the caller loads after the call.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
declare ptr @malloc(i64)
define noalias ptr @f() noinline {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp
  ret ptr %m
}
define i32 @main() {
  %p = call ptr @f()
  %q = load ptr, ptr @gp
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
