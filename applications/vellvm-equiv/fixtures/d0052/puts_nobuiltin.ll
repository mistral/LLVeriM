; D-0052 variant: @puts at the C prototype, call marked nobuiltin (LangRef c46feed:2401-2406);
; LLVM2Lean's checkLibcDefinitions admits it.
define i32 @puts(ptr %x) {
  ret i32 7
}

define i32 @main() {
  %r = call i32 @puts(ptr null) #0
  ret i32 %r
}

attributes #0 = { nobuiltin }
