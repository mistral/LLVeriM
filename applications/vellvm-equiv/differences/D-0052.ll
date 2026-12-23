; D-0052: a definition of a C library function at its C prototype, called directly.
; Vellvm runs the module's definition (ret 7); LLVM2Lean's front end refuses the module
; (checkLibcDefinitions; LangRef c46feed:14373-14377).
define i32 @puts(ptr %x) {
  ret i32 7
}

define i32 @main() {
  %r = call i32 @puts(ptr null)
  ret i32 %r
}
