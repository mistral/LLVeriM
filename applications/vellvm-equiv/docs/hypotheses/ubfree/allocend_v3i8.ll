; AccessInRange's BadAllocEnd part does not follow from UB-freedom (D-0026, vector alloca).
; Vellvm allocates and logs Store_size <3 x i8> = 3 bytes, so the store of byte 3 is BadAllocEnd (UB in
; Vellvm); LLVM2Lean's block has the alloc size 4, so the same store is defined at every oracle.
define i32 @main() {
  %p = alloca <3 x i8>, align 4
  %q = getelementptr i8, ptr %p, i64 3
  store i8 7, ptr %q, align 1
  %v = load i8, ptr %q, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
