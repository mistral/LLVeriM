; An access through `inttoptr (ptrtoint %a)`: the pointer is based on %a (LangRef), its integer's
; one contributor, whose block holds the address, so the load reads %a (stage 1; docs: pointers,
; "Resolving a pointer made from an integer"); llubi recovers the provenance and returns 7.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
