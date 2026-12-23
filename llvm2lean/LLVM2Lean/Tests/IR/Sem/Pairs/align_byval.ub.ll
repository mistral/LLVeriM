; Over-approximation (alignment over every layout): `byval(i32) align 8` reads the source at alignment 8
; ("the known alignment of the pointer specified to the call site"); a 4-aligned alloca is not
; 8-aligned under every layout.
define i32 @g(ptr byval(i32) align 8 %p) {
  %v = load i32, ptr %p, align 8
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 8 %a)
  ret i32 %r
}
