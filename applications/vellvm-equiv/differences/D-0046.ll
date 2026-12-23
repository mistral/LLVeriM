; D-0046: a module that defines a function named @malloc (not an llvm.* name).
; The IR is valid: LangRef reserves only the "llvm." prefix for intrinsics.
define i32 @malloc(i32 %x) {
  ret i32 0
}

define i32 @main() {
  ret i32 0
}
