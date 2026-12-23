; argc-drop .sim.chain.pin.caller.tail rule 6, INSTANCE: an argc @main with no alloca and no byval
; parameter that `tail` calls a defined function. The call suspends @main's frame with tail = true, so
; both of CallSuspPin's tail clauses (no byval, hasAllocaL = false) are read at a reached frame.
define i32 @main(i32 %argc, ptr %argv) {
  %v = tail call i32 @get(i32 %argc)
  ret i32 %v
}

define i32 @get(i32 %x) {
  ret i32 %x
}
