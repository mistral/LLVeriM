; A defined function's `noalias` result that points into a heap block the callee made and stored
; through its pointer argument, into the caller's `alloca`, which the caller loads after the call.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
declare ptr @malloc(i64)
define noalias ptr @f(ptr %out) noinline {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr %out
  ret ptr %m
}
define i32 @main() {
  %slot = alloca ptr
  %p = call ptr @f(ptr %slot)
  %q = load ptr, ptr %slot
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
