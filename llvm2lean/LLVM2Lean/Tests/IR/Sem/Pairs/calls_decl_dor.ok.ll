; Control of calls/decl_dor.ll: the declaration without dead_on_return.
declare void @ext(ptr)
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @ext(ptr %a)
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 1
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
