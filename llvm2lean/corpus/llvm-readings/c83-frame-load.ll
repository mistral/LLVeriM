; A load in the caller through a pointer to its callee's `alloca`, which the callee returned
; (`noinline`). LangRef reads two ways: the frame's memory is "released" and "reclaimed" at the
; return (c46feed:12323-12327), against a load from a stack object outside its lifetime returning
; poison (c46feed:3830-3832). llubi frees the frame at the return and reports the load as UB.
; FunctionAttrs marks `@leak`'s result `noalias` (an `alloca` returned is malloc-like) and DSE
; deletes `@leak`'s store (every `alloca` is invisible to the caller after the return); both hold
; under either reading. The load's value is frozen and masked, so it reaches no output.
; CLANG: no
; LangRef c46feed:12323-12327 against :3830-3832. Ours (0.2.0): defined, the load gives poison
; (`Mem.endAll`, the frame's blocks dead); the reading this case supports: llubi's, UB.
; PASSES: function-attrs dse
define ptr @leak() noinline {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  ret ptr %a
}
define i32 @main() {
  %p = call ptr @leak()
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %z = and i32 %f, 0
  %r = add i32 %z, 3
  ret i32 %r
}
