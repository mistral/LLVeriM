; A defined function's `noalias` result that points into a heap block made before the call, which
; the caller reaches through a load.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
declare ptr @malloc(i64)
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define void @init() noinline {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp
  ret void
}
define i32 @main() {
  call void @init()
  %q = load ptr, ptr @gp
  %p = call ptr @f()
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
