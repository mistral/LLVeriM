; rule 6, NoUnnamedAddrObs mutation: ptrtoint of an unnamed_addr constant global,
; observed in the return value.
@g = private unnamed_addr constant i32 7

define i32 @main() {
  %a = ptrtoint ptr @g to i64
  %c = icmp ne i64 %a, 0
  %r = zext i1 %c to i32
  ret i32 %r
}
