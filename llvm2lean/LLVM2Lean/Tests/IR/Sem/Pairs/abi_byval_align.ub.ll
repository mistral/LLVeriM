; byval at different alignments (LangRef c46feed:1380-1384: byval's align is "the alignment of the
; stack slot to form", which places the stack arguments after it).
define i32 @g(ptr byval(i32) align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 16
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 16 %a)
  ret i32 %r
}
