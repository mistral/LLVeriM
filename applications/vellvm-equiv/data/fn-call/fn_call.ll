; Per-call equivalence (FnF4Examples). Each function is called on its own
; through interpreter_gen / runAt; @main only makes the module a whole program.
@g = global i32 0
@a = global [2 x i32] [i32 10, i32 20]

; stores its argument to @g and returns it (final-memory instance and mutation)
define i32 @set(i32 %x) {
  store i32 %x, ptr @g, align 4
  ret i32 %x
}

; loads @a[%i] (run hypotheses scoped to the arguments: in bounds for 1, out of bounds for 5)
define i32 @get(i64 %i) {
  %q = getelementptr [2 x i32], ptr @a, i64 0, i64 %i
  %x = load i32, ptr %q, align 4
  ret i32 %x
}

; stores a poison value to @g (x = INT_MAX: `add nsw` overflows) and returns 0 (padding-slack mutation)
define i32 @setp(i32 %x) {
  %y = add nsw i32 %x, 1
  store i32 %y, ptr @g, align 4
  ret i32 0
}

define i32 @main() {
  %r = call i32 @set(i32 5)
  ret i32 %r
}
