; A definition whose result is not its `returned` argument: InstCombine replaces the call's
; result by the argument.
; CLANG: yes
; LangRef c46feed:1625-1633: `returned` is a hint, "not checked or enforced when generating the
; callee"; no consequence is stated. Ours: UB (`returnedArgsBad`, `CalleeLate.retdBad`).
; PASSES: instcombine
define i32 @id(i32 returned %x) noinline {
  %y = add i32 %x, 1
  ret i32 %y
}
define i32 @main() {
  %r = call i32 @id(i32 3)
  ret i32 %r
}
