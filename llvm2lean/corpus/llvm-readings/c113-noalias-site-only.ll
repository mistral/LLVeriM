; A call site's `noalias` on the result of a defined function that does not mark it; the result
; points into the caller's `alloca`. LLVM reads the call as a new object from either side.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @main() {
  %a = alloca i32
  store ptr %a, ptr @gp
  %p = call noalias ptr @f()
  store i32 1, ptr %a
  store i32 2, ptr %p
  %v = load i32, ptr %a
  ret i32 %v
}
