; `opt -passes=function-attrs` output: `@f`'s `captures(address)` parameter goes to a
; `memory(read)` external, which cannot keep it; a later external call is then defined.
declare void @h(ptr) memory(read) nounwind willreturn
declare void @w()
define void @f(ptr nofree readonly captures(address) %p) {
  call void @h(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  call void @w()
  %v = load i32, ptr %a
  ret i32 %v
}
