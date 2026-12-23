; A `cmpxchg` on read-only memory: a failed one is a load (defined), a successful one writes and is
; UB. The "ub" side succeeds (expects 5); the control fails (expects 6) and returns the value read.
@g = constant i32 5, align 4

define i32 @main() {
  %r = cmpxchg ptr @g, i32 5, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}
