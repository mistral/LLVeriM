; A definition whose result is not its `returned` argument: UB, LLVM's reading (docs: readings
; of LangRef, "A result other than the returned argument"): LangRef gives the claim no
; consequence (c46feed:1629-1630), but LLVM 23.1.6's InstCombine replaces the call's result by
; the argument (llubi returns 4; after instcombine, 3).
define i32 @id(i32 returned %x) noinline {
  %y = add i32 %x, 1
  ret i32 %y
}
define i32 @main() {
  %r = call i32 @id(i32 3)
  ret i32 %r
}
