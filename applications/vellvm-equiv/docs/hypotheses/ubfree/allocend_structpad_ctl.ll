; A struct alloca with tail padding. Vellvm's Store_size of
; {i32, i8} is pad_to 4 (5) = 8, LLVM2Lean's alloc size is 8: the byte at offset 7 (padding) is inside
; both blocks, so BadAllocEnd and LLVM2Lean's bounds agree here (only vector allocas differ).
define i32 @main() {
  %p = alloca {i32, i8}, align 4
  %q = getelementptr i8, ptr %p, i64 7
  store i8 7, ptr %q, align 1
  %v = load i8, ptr %q, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
