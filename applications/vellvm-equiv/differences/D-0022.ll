; A defined function's `noalias` result that aliases a global the caller sees.
; CLANG: yes
; LangRef c46feed:1510ff (noalias on a return value). Ours: UB up to v0.3.1, `unsupported` since (D-0022).
; PASSES: gvn
@g = global i32 0
define noalias ptr @f() noinline {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr @g
  store i32 2, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
