; byval at two named structures with one body (LangRef c46feed:649-650: "identified types are never
; uniqued"). A byval type is "only used for its allocation size and alignment" (c46feed:1373-1374),
; so byval(%A) and byval(%B) make one copy: defined here (ret 7), where llubi reports a mismatch.
%A = type { i32 }
%B = type { i32 }
define i32 @g(ptr byval(%B) align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca %A, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(%A) align 4 %a)
  ret i32 %r
}
