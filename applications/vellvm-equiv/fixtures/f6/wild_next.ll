; NoWildAccess mutation (D-0038 with small values): an 8-byte load through
; inttoptr(ptrtoint @g4 + 4) reads @g4's high half and the first 4 bytes of the next global @g5.
; Returns the upper 4 bytes of the load (@g5's low half, 7, when Vellvm packs @g5 after @g4).
@g4 = global i64 21474836489
@g5 = global i64 7

define i32 @main() {
  %a = ptrtoint ptr @g4 to i64
  %b = add i64 %a, 4
  %p = inttoptr i64 %b to ptr
  %v = load i64, ptr %p, align 1
  %h = lshr i64 %v, 32
  %r = trunc i64 %h to i32
  ret i32 %r
}
