; rule-6 program: per-call equivalence with a pointer argument into a caller
; `alloca` block (FnF4PtrLocalExamples). @main allocates %p, stores 5, then calls @wr9(%p) from
; that mid-run state; @wr9 writes 9 through %p and returns what it reads back. @wr7 is the mutated
; callee (it writes 7): both are defined, so the mutation is not UB on either side (N4).
define i32 @wr9(ptr %p) {
  store i32 9, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

define i32 @wr7(ptr %p) {
  store i32 7, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

define i32 @main() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %r = call i32 @wr9(ptr %p)
  %y = load i32, ptr %p, align 4
  %s = add i32 %r, %y
  ret i32 %s
}
