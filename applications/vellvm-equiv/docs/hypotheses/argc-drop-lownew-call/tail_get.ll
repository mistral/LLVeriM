; argc-drop .sim.low.new.rest.call rule 6, INSTANCE (tail): an argc @main with no alloca and no byval
; parameter `tail` calls a defined function (argc_tail.ll). fnStep at the
; call runs beginCall, then hideFrame (tail), then retAttrs; the block count does not grow.
define i32 @main(i32 %argc, ptr %argv) {
  %v = tail call i32 @get(i32 %argc)
  ret i32 %v
}

define i32 @get(i32 %x) {
  ret i32 %x
}
