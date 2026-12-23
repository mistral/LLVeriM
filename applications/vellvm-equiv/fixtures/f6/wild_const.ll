; rule 6, NoWildAccess mutation (no object): a load through inttoptr of a constant address
; that no allocation of either run covers.
define i32 @main() {
  %p = inttoptr i64 4096 to ptr
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
