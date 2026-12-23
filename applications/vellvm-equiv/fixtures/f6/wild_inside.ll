; rule 6, NoWildAccess instance (nonzero offset inside the object): a 4-byte load through
; inttoptr(ptrtoint @g4 + 4), @g4's high half (5), within @g4's bounds.
@g4 = global i64 21474836489
@g5 = global i64 7

define i32 @main() {
  %a = ptrtoint ptr @g4 to i64
  %b = add i64 %a, 4
  %p = inttoptr i64 %b to ptr
  %v = load i32, ptr %p, align 1
  ret i32 %v
}
