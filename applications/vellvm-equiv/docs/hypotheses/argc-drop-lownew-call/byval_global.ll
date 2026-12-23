; argc-drop .sim.low.new.rest.call rule 6, MUTATION: @main passes the global @g `byval` to @f. Outside
; F3 (funcL3's `fn.paramAttrs.all (· = {})` and the call site's attributes), so outside F6. fnStep at
; the call runs beginCall, whose makeCopies allocates the byval copy: the block count grows by one.
@g = global i32 7

define i32 @main(i32 %argc, ptr %argv) {
  %r = call i32 @f(ptr byval(i32) align 4 @g)
  ret i32 %r
}

define i32 @f(ptr byval(i32) align 4 %q) {
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
