; rule 6, AddrAdmissible instance (exact form; reuse after free): Vellvm gives the second
; malloc(8) the freed block's address. That address is below LLVM2Lean's hwm but disjoint from its
; live blocks, so the exact form admits it. The program compares the two addresses.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %a = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 8)
  %b = ptrtoint ptr %q to i64
  %c = icmp eq i64 %a, %b
  %r = zext i1 %c to i32
  call void @free(ptr %q)
  ret i32 %r
}
