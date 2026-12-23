@g = constant i32 5, align 4

define i32 @main() {
  %r = cmpxchg ptr @g, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}
