define i32 @main() {
  %q = inttoptr i64 4096 to ptr
  %g = getelementptr inbounds i8, ptr %q, i64 8
  %a = ptrtoint ptr %g to i64
  %c = icmp eq i64 %a, 4104
  %r = zext i1 %c to i32
  ret i32 %r
}
