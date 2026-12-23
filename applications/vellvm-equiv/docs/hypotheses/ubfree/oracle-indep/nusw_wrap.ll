; a `getelementptr nusw` without `inbounds`
; checks address wrap on the run's own address (IR/Sem/Gep.lean, the blockAddr? branch).
; @g2 - 16 + 16 is @g2 again; at Orc.zero main returns 2. When @g2 is placed at an address
; below 16 (oracle list [2^40, 8]: @g1 at 2^40, @g2 at 8), the first step wraps: poison, then UB.
; F4 allows no global `align` annotation, and
; an i32 global is 4-aligned without it, so this copy is in F4 (`inF4_nw`).
@g1 = global i32 1
@g2 = global i32 2

define i32 @main() {
  %p = getelementptr nusw i8, ptr @g2, i64 -16
  %q = getelementptr nusw i8, ptr %p, i64 16
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
