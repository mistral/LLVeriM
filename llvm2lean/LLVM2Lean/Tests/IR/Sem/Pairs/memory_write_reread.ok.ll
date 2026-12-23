; memory(write): a load of a global after the function's own store reads what it stored (LangRef
; `memory`: "the function may still internally read the location after writing it"): 9.
@g = global i32 7
define i32 @f() memory(write) {
  store i32 9, ptr @g
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
