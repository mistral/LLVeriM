; argc-drop C coverage, rule 6 mutation:
; @main's second head is a call through a function pointer, an `.indirect` callee in
; LLVM2Lean's IR. The machine steps on from it, but the head is in none of the chain cases 2 to 6;
; only ChainF6 (CalleeRel has no indirect case) refutes it.

define i32 @callee() {
  ret i32 7
}

define i32 @main() {
  %f = select i1 true, ptr @callee, ptr @callee
  %r = call i32 %f()
  ret i32 %r
}
