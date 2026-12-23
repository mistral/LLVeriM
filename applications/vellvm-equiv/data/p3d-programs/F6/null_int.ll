; P3d F6: inttoptr 0 is null; ptrtoint of null is 0; icmp of null
define i32 @main() {
entry:
  %n = inttoptr i64 0 to ptr
  %i = ptrtoint ptr %n to i32
  %z = icmp eq ptr %n, null
  %b = zext i1 %z to i32
  %r = add i32 %i, %b
  ret i32 %r
}
