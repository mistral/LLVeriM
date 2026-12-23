; a pointer return (FnF4PtrRetExamples). Not in F4: protoX rejects
; a ptr-returning definition (D-0001), so PtrCall's ptr-return case has no F4 instance.
; Vellvm runs @main to i32 5; LLVM2Lean's @id(@g) returns @g (kernel).
@g = global i32 5
@h = global i32 7

; returns its pointer argument
define ptr @id(ptr %p) {
  ret ptr %p
}

; loads through its pointer argument
define i32 @ld(ptr %p) {
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

define i32 @main() {
  %q = call ptr @id(ptr @g)
  %x = call i32 @ld(ptr %q)
  ret i32 %x
}
