; The control of `cmpxchg_dead.ub.ll`: the object is alive, the comparison fails, the value read is
; returned.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}
