; rule 6, NoWildAccess instance: D-0038.ll with the inttoptr address at @g4's start
; (ptrtoint @g4 + 0), so the 8-byte load stays inside @g4 and resolves to it on both sides.
; Returns @g4's high half (5). The values are below 256 because llvm2lean-run reports an exit status.
@g4 = global i64 21474836489
@g5 = global i64 7

define i32 @main() {
  %a = ptrtoint ptr @g4 to i64
  %b = add i64 %a, 0
  %p = inttoptr i64 %b to ptr
  %v = load i64, ptr %p, align 1
  %h = lshr i64 %v, 32
  %r = trunc i64 %h to i32
  ret i32 %r
}
