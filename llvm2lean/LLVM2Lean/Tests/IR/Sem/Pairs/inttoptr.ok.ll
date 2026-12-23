; inttoptr: the load goes through the original pointer; the round trip is only computed.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
