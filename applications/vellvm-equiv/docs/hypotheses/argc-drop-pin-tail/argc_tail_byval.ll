; argc-drop .sim.chain.pin.caller.tail rule 6, MUTATION (byval clause): @f has a byval parameter and
; no alloca, and `tail` calls a defined function. The reached tail frame of @f has tl = true and a
; byval parameter, so CallSuspPin's no-byval tail clause fails there (hasAllocaL @f = false, so the
; alloca clause does not). Outside F3 by funcL3's `fn.paramAttrs.all (· = {})` (FragmentF3.lean:747):
; the byval attribute itself.
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 %argc, ptr %p, align 4
  %r = call i32 @f(ptr byval(i32) align 4 %p)
  ret i32 %r
}

define i32 @f(ptr byval(i32) align 4 %q) {
  %x = load i32, ptr %q, align 4
  %v = tail call i32 @get(i32 %x)
  ret i32 %v
}

define i32 @get(i32 %x) {
  ret i32 %x
}
