; A callee called with `musttail` loads from its caller's `alloca`, which it reaches through a global.
; CLANG: yes
; LangRef c46feed:14193: "Both markers imply that the callee does not access any
; value derived from the caller's stack frame". Ours: UB (`Mem.tailAllocaMsg`).
; PASSES: dse
@gp = global ptr null
define i32 @g() noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @f() noinline {
  %a = alloca i32
  store ptr %a, ptr @gp
  store i32 42, ptr %a
  %r = musttail call i32 @g()
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
