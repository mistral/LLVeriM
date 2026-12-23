; rule-6 program: per-call equivalence with pointer parameters (FnF4PtrExamples). Each
; function is called on its own through interpreter_gen / runAt, with a pointer to a global as its
; argument; @main only makes the module a whole program.
@g = global i32 5
@h = global i32 7

; loads through its pointer argument (instance @rd(@g) = 5; mutation: @g against @h, 5 against 7)
define i32 @rd(ptr %p) {
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

; stores its second argument through its pointer argument (final-memory instance and mutation)
define i32 @st(ptr %p, i32 %x) {
  store i32 %x, ptr %p, align 4
  ret i32 0
}

define i32 @main() {
  %r = call i32 @rd(ptr @g)
  ret i32 %r
}
