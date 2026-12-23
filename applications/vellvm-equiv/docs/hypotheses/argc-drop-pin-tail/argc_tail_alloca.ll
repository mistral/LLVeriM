; argc-drop .sim.chain.pin.caller.tail rule 6, MUTATION: argc_tail.ll with an `alloca` in @main
; (outside F3, so outside F6: D-0021's clause, `tail` only in a function without `alloca`). The `tail`
; call suspends @main's frame with tail = true while hasAllocaL @main = true, so the reached frame is
; CallSuspPin at no call.
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  %v = tail call i32 @get(i32 %argc)
  ret i32 %v
}

define i32 @get(i32 %x) {
  ret i32 %x
}
