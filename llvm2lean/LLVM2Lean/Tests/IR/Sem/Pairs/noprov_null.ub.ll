; An access through the address 0 without provenance is UB (the null pointer of address space 0 is
; associated with no address); the control loads through the alloca.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %q = inttoptr i64 0 to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
