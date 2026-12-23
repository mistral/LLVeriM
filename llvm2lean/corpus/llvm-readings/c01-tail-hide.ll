; A load from a caller's alloca by a callee called with `tail`.
; CLANG: yes
; LangRef c46feed:14193: "Both markers imply that the callee does not access any
; value derived from the caller's stack frame". Ours: UB (`Mem.tailAllocaMsg`).
; PASSES: dse
define i32 @g(ptr %p) noinline {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}
