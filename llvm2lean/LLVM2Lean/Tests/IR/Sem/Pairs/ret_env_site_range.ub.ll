; F1 on an environment frame: @ext is no built-in, so the environment chooses its result among
; the values its declaration allows (noundef: not poison); the zero oracle answers 0, outside the
; call site's range [1, 2): poison, which the declaration's noundef makes UB.
declare noundef i32 @ext()
define i32 @main() {
  %r = call range(i32 1, 2) i32 @ext()
  ret i32 5
}
