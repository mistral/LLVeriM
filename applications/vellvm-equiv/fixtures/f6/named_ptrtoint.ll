; rule 6, NoUnnamedAddrObs instance: unnamed_ptrtoint.ll without unnamed_addr.
@g = private constant i32 7

define i32 @main() {
  %a = ptrtoint ptr @g to i64
  %c = icmp ne i64 %a, 0
  %r = zext i1 %c to i32
  ret i32 %r
}
