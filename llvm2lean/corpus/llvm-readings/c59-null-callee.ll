; A call through a null pointer on one path: InstCombine marks the call unreachable and
; `-O2` folds the path away (`f` returns 0).
; CLANG: no
; LangRef c46feed:3849-3850: a null pointer in the default address space is associated with no
; address; no rule names a call through it. Ours: UB (`Callee.resolve`).
; PASSES: instcombine
define i32 @f(i1 %c) noinline {
entry:
  br i1 %c, label %bad, label %ok
bad:
  %r = call i32 null()
  ret i32 1
ok:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}
